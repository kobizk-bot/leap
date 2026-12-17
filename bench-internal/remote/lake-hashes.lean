import Lake
open Lake System

/-!
`lean --run lake-hashes.lean artifacts DIR`: the files of a Lake artifact cache directory whose content does not hash
to their name, one path per line. `lean --run lake-hashes.lean outputs DIR`: the build outputs under DIR (a Lake
build directory) whose content does not hash to the value their `FILE.hash` holds. Hashes are Lake's: `Hash.ofByteArray`
of the bytes, or for text files of the text with normalized line endings.
-/

def hashMatches (bytes : ByteArray) (hex : String) : Bool :=
  (Hash.ofByteArray bytes).hex == hex ||
    match String.fromUTF8? bytes with
    | some s => (Hash.ofString s.crlfToLf).hex == hex
    | none => false

partial def walk (dir : FilePath) (f : FilePath → IO Unit) : IO Unit := do
  for e in ← dir.readDir do
    if ← e.path.isDir then walk e.path f else f e.path

def main : List String → IO UInt32
  | ["artifacts", dir] => do
    for e in ← (dir : FilePath).readDir do
      let stem := (e.fileName.splitOn ".").head!
      if stem.length == 16 && !(← e.path.isDir) then
        unless hashMatches (← IO.FS.readBinFile e.path) stem do IO.println e.path
    return 0
  | ["outputs", dir] => do
    walk dir fun p => do
      if p.extension == some "hash" then
        let out := p.withExtension ""
        if ← out.pathExists then
          unless hashMatches (← IO.FS.readBinFile out) (String.ofList ((← IO.FS.readFile p).toList.filter Char.isAlphanum)) do IO.println out
    return 0
  | _ => do IO.eprintln "usage: lake-hashes.lean artifacts DIR | outputs DIR"; return 2
