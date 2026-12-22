"""bench/gate/aarch64-calls.py OBJDUMP DIR: the calls in the AArch64 objects of a library (every .o file under DIR,
disassembled with llvm-objdump OBJDUMP) whose callee pops its stack arguments, which LLVM miscompiles around (llvm/llvm-project#247777;
leap/lean-native/src/emit.rs, `tail_shimmed`).

Such a call is a `bl` or `blr` that a `sub sp, sp, #N` follows, which reserves the popped bytes again. The emitter makes
them only where nothing is live across the call: in its shims and the interpreter's entries, whose code after the call
is the epilogue alone. Exits 1, with examples, when another function makes one (LLVM may put a spill reload before the
`sub`, off by the popped bytes), when an instruction does access the stack there, or when the whole library has none."""
import re
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Iterable, Iterator

INSTRUCTION = re.compile(r'^\s*[0-9a-f]+:\s+(?:[0-9a-f]{8}\s+)?(\S.*)$')
CALL = re.compile(r'blr?\s')
LEAVES = re.compile(r'(?:b|br|ret|cbz|cbnz|tbz|tbnz|b\.\w+|blr?)\b')
RESERVE = re.compile(r'sub\s+sp, sp, #')
EPILOGUE = re.compile(r'(?:ldp|ldr)\s.*\[sp|add\s+sp, sp, #')
WINDOW = 16


def functions(lines: Iterable[str]) -> Iterator[list[str]]:
    """The instructions of each symbol's code (several functions' where private ones have no symbol)."""
    run: list[str] = []
    for line in lines:
        m = INSTRUCTION.match(line)
        if m is None:
            if line.endswith('>:\n') and run:
                yield run
                run = []
            continue
        run.append(re.sub(r'\s+', ' ', m.group(1).split('//')[0]).strip())
    if run:
        yield run


def popping_calls(code: list[str]) -> Iterator[tuple[int, int]]:
    """The indices of each call and of the `sub sp` that reserves its popped arguments."""
    for i, instruction in enumerate(code):
        if not CALL.match(instruction):
            continue
        for j in range(i + 1, min(i + WINDOW, len(code))):
            if RESERVE.match(code[j]):
                yield i, j
                break
            if LEAVES.match(code[j]):
                break


def nothing_live(code: list[str], reserve: int) -> bool:
    """Whether only the epilogue follows the `sub sp` at RESERVE: a shim's or an entry's call."""
    for instruction in code[reserve + 1:]:
        if instruction == 'ret':
            return True
        if not EPILOGUE.match(instruction):
            return False
    return False


def scan(objdump: str, files: list[str]) -> tuple[int, list[str], list[str]]:
    """The calls of FILES: how many have nothing live, those exposed and those corrupt."""
    shims = 0
    exposed: list[str] = []
    corrupt: list[str] = []
    with subprocess.Popen([objdump, '-d', '--no-show-raw-insn', *files], stdout=subprocess.PIPE, text=True) as p:
        assert p.stdout is not None
        for code in functions(p.stdout):
            for call, reserve in popping_calls(code):
                text = ' ; '.join(code[call:reserve + 1])
                if any('[sp' in x for x in code[call + 1:reserve]):
                    corrupt.append(text)
                elif nothing_live(code, reserve):
                    shims += 1
                else:
                    exposed.append(text)
    if p.returncode:
        raise RuntimeError(f'{objdump} failed on {files[0]} or one of the {len(files) - 1} after it')
    return shims, exposed, corrupt


def main(objdump: str, root: str) -> int:
    files = sorted(map(str, Path(root).rglob('*.o')))
    batches = [files[i:i + 64] for i in range(0, len(files), 64)]
    with ProcessPoolExecutor() as pool:
        found = list(pool.map(scan, [objdump] * len(batches), batches))
    shims = sum(f[0] for f in found)
    exposed = [text for f in found for text in f[1]]
    corrupt = [text for f in found for text in f[2]]
    print(f'aarch64-calls: {len(files)} files, {shims} calls with nothing live, {len(exposed)} exposed, {len(corrupt)} corrupt')
    for kind, texts in (('corrupt', corrupt), ('exposed', exposed)):
        for text in texts[:5]:
            print(f'  {kind}: {text}')
    if not shims:
        print('aarch64-calls: no call of a function with stack arguments: not AArch64 native code of leap?')
    return 1 if exposed or corrupt or not shims else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1], sys.argv[2]))
