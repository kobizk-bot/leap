//! Fibers: a machine stack and a saved context, switched on one OS thread (x86-64 System V, and AArch64 AAPCS64).
//!
//! A suspended fiber's context is its stack pointer: [`switch`] pushes the callee-saved registers and the floating-point
//! control words on the running stack, saves the stack pointer, and restores another fiber's the same way. A new
//! fiber's stack is laid out as if it had been suspended at the start of [`trampoline`], which calls its entry.
use std::arch::naked_asm;

/// A fiber's stack, as large as the elaboration thread's: deep elaborations run on fibers too.
pub const STACK_BYTES: usize = 1 << 30;
/// The inaccessible pages below a stack, which turn an overflow into a fault rather than a write past it.
const GUARD_BYTES: usize = 1 << 16;

/// A reserved stack (`STACK_BYTES`, committed as it is touched) with a guard below it.
pub struct Stack {
    base: *mut u8,
}

impl Stack {
    pub fn new() -> Stack {
        let size = STACK_BYTES + GUARD_BYTES;
        let base = unsafe {
            libc::mmap(std::ptr::null_mut(), size, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE, -1, 0)
        };
        assert!(base != libc::MAP_FAILED, "reserving a fiber's stack");
        unsafe { libc::mprotect(base, GUARD_BYTES, libc::PROT_NONE) };
        Stack { base: base as *mut u8 }
    }
    /// The stack's highest address, where it starts.
    pub fn top(&self) -> usize {
        self.base as usize + GUARD_BYTES + STACK_BYTES
    }
    /// The guard below the stack, `[low, high)`.
    pub fn guard(&self) -> (usize, usize) {
        (self.base as usize, self.base as usize + GUARD_BYTES)
    }
    /// Discard a finished fiber's pages. Keep the top 32 KiB (a host page, where that is larger) on the next stack to
    /// run: short tasks touch these pages on every switch into a fresh fiber.
    pub fn release(&self, keep_top: bool) {
        let kept = if keep_top { (32usize << 10).next_multiple_of(leap_sys::mmap::page_size()) } else { 0 };
        let discard = STACK_BYTES - kept;
        unsafe { libc::madvise(self.base.add(GUARD_BYTES) as *mut libc::c_void, discard, libc::MADV_DONTNEED) };
    }
}

impl Drop for Stack {
    fn drop(&mut self) {
        unsafe { libc::munmap(self.base as *mut libc::c_void, STACK_BYTES + GUARD_BYTES) };
    }
}

/// A suspended fiber's stack pointer.
pub type Sp = *mut u8;

/// Suspend the running fiber, saving its stack pointer at `save`, and resume the one suspended at `to`.
///
/// x86-64 pushes rbp, rbx, r12..r15 and a word of MXCSR and the x87 control word. AArch64 stores a 176-byte frame, 16-byte
/// aligned as `sp` must be: x19..x28, the frame pointer x29 and the link register x30 at 0..96, the low halves d8..d15 of
/// v8..v15 at 96..160, and FPCR at 160.
///
/// # Safety
/// `to` is a stack pointer [`switch`] saved or [`prepare`] made, of a fiber not running.
#[unsafe(naked)]
pub unsafe extern "C" fn switch(save: *mut Sp, to: Sp) {
    #[cfg(target_arch = "x86_64")]
    naked_asm!(
        "push rbp",
        "push rbx",
        "push r12",
        "push r13",
        "push r14",
        "push r15",
        "sub rsp, 8",
        "stmxcsr [rsp]",
        "fnstcw [rsp + 4]",
        "mov [rdi], rsp",
        "mov rsp, rsi",
        "ldmxcsr [rsp]",
        "fldcw [rsp + 4]",
        "add rsp, 8",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rbx",
        "pop rbp",
        "ret",
    );
    #[cfg(target_arch = "aarch64")]
    naked_asm!(
        "sub sp, sp, #176",
        "stp x19, x20, [sp, #0]",
        "stp x21, x22, [sp, #16]",
        "stp x23, x24, [sp, #32]",
        "stp x25, x26, [sp, #48]",
        "stp x27, x28, [sp, #64]",
        "stp x29, x30, [sp, #80]",
        "stp d8, d9, [sp, #96]",
        "stp d10, d11, [sp, #112]",
        "stp d12, d13, [sp, #128]",
        "stp d14, d15, [sp, #144]",
        "mrs x9, fpcr",
        "str x9, [sp, #160]",
        "mov x9, sp",
        "str x9, [x0]",
        "mov sp, x1",
        "ldr x9, [sp, #160]",
        "msr fpcr, x9",
        "ldp x19, x20, [sp, #0]",
        "ldp x21, x22, [sp, #16]",
        "ldp x23, x24, [sp, #32]",
        "ldp x25, x26, [sp, #48]",
        "ldp x27, x28, [sp, #64]",
        "ldp x29, x30, [sp, #80]",
        "ldp d8, d9, [sp, #96]",
        "ldp d10, d11, [sp, #112]",
        "ldp d12, d13, [sp, #128]",
        "ldp d14, d15, [sp, #144]",
        "add sp, sp, #176",
        "ret",
    );
}

/// A new fiber's first code: its entry (`r13`, `x20`) with its argument (`r12`, `x19`). The entry never returns.
#[unsafe(naked)]
unsafe extern "C" fn trampoline() {
    #[cfg(target_arch = "x86_64")]
    naked_asm!("mov rdi, r12", "call r13", "ud2");
    #[cfg(target_arch = "aarch64")]
    naked_asm!("mov x0, x19", "blr x20", "brk #1");
}

/// The stack pointer of a fiber on `stack` that, switched to, runs `entry(arg)`.
pub fn prepare(stack: &Stack, entry: extern "C" fn(usize) -> !, arg: usize) -> Sp {
    let (entry, arg, start) = (entry as usize as u64, arg as u64, trampoline as *const () as usize as u64);
    // From the stack pointer up: MXCSR's and the x87 control word's defaults, r15, r14, r13, r12, rbx, rbp, the return
    // address.
    #[cfg(target_arch = "x86_64")]
    let frame: [u64; 8] = [0x1f80 | (0x037f << 32), 0, 0, entry, arg, 0, 0, start];
    // [`switch`]'s frame: x19, x20, and x30, the return address. x29 is 0, which ends a walk of frame pointers, and so is
    // FPCR, its default (round to nearest).
    #[cfg(target_arch = "aarch64")]
    let frame: [u64; 22] = { let mut f = [0; 22]; (f[0], f[1], f[11]) = (arg, entry, start); f };
    let sp = (stack.top() & !15) - size_of_val(&frame);
    unsafe { std::ptr::copy_nonoverlapping(frame.as_ptr(), sp as *mut u64, frame.len()) };
    sp as Sp
}
