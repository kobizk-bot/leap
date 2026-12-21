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
    /// Discard a finished fiber's pages. Keep the top eight pages on the next stack to run:
    /// short tasks touch these pages on every switch into a fresh fiber.
    pub fn release(&self, keep_top: bool) {
        let discard = if keep_top { STACK_BYTES - (32 << 10) } else { STACK_BYTES };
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
/// # Safety
/// `to` is a stack pointer [`switch`] saved or [`prepare`] made, of a fiber not running.
#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
pub unsafe extern "C" fn switch(save: *mut Sp, to: Sp) {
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
    )
}

/// A new fiber's first code: its entry (`r13`) with its argument (`r12`). The entry never returns.
#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
unsafe extern "C" fn trampoline() {
    naked_asm!("mov rdi, r12", "call r13", "ud2")
}

/// The stack pointer of a fiber on `stack` that, switched to, runs `entry(arg)`.
#[cfg(target_arch = "x86_64")]
pub fn prepare(stack: &Stack, entry: extern "C" fn(usize) -> !, arg: usize) -> Sp {
    // From the stack pointer up: the control words, r15, r14, r13, r12, rbx, rbp, the return address.
    let top = stack.top() & !15;
    let sp = (top - 64) as *mut u64;
    unsafe {
        // MXCSR's and the x87 control word's defaults.
        *sp = 0x1f80 | (0x037f << 32);
        *sp.add(1) = 0;
        *sp.add(2) = 0;
        *sp.add(3) = entry as usize as u64;
        *sp.add(4) = arg as u64;
        *sp.add(5) = 0;
        *sp.add(6) = 0;
        *sp.add(7) = trampoline as *const () as usize as u64;
    }
    sp as Sp
}

// AArch64 (AAPCS64): the callee-saved x19..x28, the frame pointer x29, the link register x30, the low halves d8..d15
// of v8..v15, and FPCR, in a 176-byte frame (16-byte aligned):
//   [sp+0]   x19 x20   [sp+16]  x21 x22   [sp+32]  x23 x24   [sp+48] x25 x26   [sp+64] x27 x28
//   [sp+80]  x29 x30   [sp+96]  d8  d9    [sp+112] d10 d11   [sp+128] d12 d13  [sp+144] d14 d15
//   [sp+160] fpcr, padding
#[cfg(target_arch = "aarch64")]
const FRAME: usize = 176;

/// Suspend the running fiber, saving its stack pointer at `save`, and resume the one suspended at `to`.
///
/// # Safety
/// `to` is a stack pointer [`switch`] saved or [`prepare`] made, of a fiber not running.
#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
pub unsafe extern "C" fn switch(save: *mut Sp, to: Sp) {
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
    )
}

/// A new fiber's first code: its entry (`x20`) with its argument (`x19`). The entry never returns.
#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
unsafe extern "C" fn trampoline() {
    naked_asm!("mov x0, x19", "blr x20", "brk #1")
}

/// The stack pointer of a fiber on `stack` that, switched to, runs `entry(arg)`.
#[cfg(target_arch = "aarch64")]
pub fn prepare(stack: &Stack, entry: extern "C" fn(usize) -> !, arg: usize) -> Sp {
    let top = stack.top() & !15;
    let sp = (top - FRAME) as *mut u64;
    unsafe {
        for i in 0..FRAME / 8 {
            *sp.add(i) = 0;
        }
        *sp.add(0) = arg as u64; // x19
        *sp.add(1) = entry as usize as u64; // x20
        // x29 = 0 ends frame-pointer walks; x30, the return address, is the trampoline. FPCR 0: round to nearest.
        *sp.add(11) = trampoline as *const () as usize as u64;
    }
    sp as Sp
}
