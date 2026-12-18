"""Read the shipped Linux x86-64 native adapter tables, using the release's version 24 ABI."""
import argparse
import json
import mmap
from pathlib import Path
import struct
import subprocess

from replay import checksum


def readelf(path, option):
    return subprocess.check_output(["readelf", "-W", option, path], text=True).splitlines()


class Image:
    def __init__(self, path, data):
        self.data = data
        if data[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<HH", data, 16) != (3, 62):
            raise ValueError(f"{path}: expected a little-endian x86-64 shared object")
        self.segments = []
        for line in readelf(path, "-l"):
            row = line.split()
            if row and row[0] == "LOAD":
                offset, address, _, size = (int(s, 16) for s in row[1:5])
                self.segments.append((address, address + size, offset, "E" in row[6:-1]))
        self.symbols = [row for line in readelf(path, "--dyn-syms") if len(row := line.split()) == 8
                        and row[0][:-1].isdigit()]

    def offset(self, address, size, executable=False):
        for start, end, offset, code in self.segments:
            if start <= address and address + size <= end and (not executable or code):
                return offset + address - start
        raise ValueError(f"unmapped file-backed range {address:#x}+{size:#x}")

    def unpack(self, layout, address):
        return struct.unpack_from(layout, self.data, self.offset(address, struct.calcsize(layout)))

    def rel64(self, address):
        off, = self.unpack("<q", address)
        if not off:
            raise ValueError(f"null self-relative offset at {address:#x}")
        return address + off


def inventory(path, out):
    with path.open("rb") as file, mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ) as data:
        elf = Image(path, data)
        index, = (int(row[1], 16) for row in elf.symbols if row[7] == "leap_native_index"
                  and row[2:4] == ["40", "OBJECT"] and row[6] != "UND")
        version, count = elf.unpack("<QQ", index)
        if version != 24 or not count:
            raise ValueError(f"{path}: unsupported or empty native index")
        modules = elf.rel64(index + 16)
        elf.offset(modules, 8 * count)
        direct = set()
        adapters = set()
        total = 0
        with (out / f"{path.name}.jsonl").open("w") as stream:
            for i in range(count):
                desc = elf.rel64(modules + 8 * i)
                nfuns, = elf.unpack("<Q", desc + 24)
                if not nfuns:
                    continue
                funs = elf.rel64(desc + 32)
                offset = elf.offset(funs, nfuns * 20)
                hash_offset = elf.offset(elf.rel64(desc + 16), 32)
                stream.write(json.dumps({"module": i, "descriptor": desc, "count": nfuns,
                                         "imageHash": data[hash_offset:hash_offset + 32].hex()}) + "\n")
                for k in range(nfuns):
                    addr = funs + 20 * k
                    decl, arity, body, adapter, name = struct.unpack_from("<IIiii", data, offset + 20*k)
                    if not body or not adapter:
                        raise ValueError(f"{path}: null code at module {i} entry {k}")
                    body += addr + 8
                    adapter += addr + 12
                    elf.offset(body, 1, executable=True)
                    elf.offset(adapter, 1, executable=True)
                    direct.add(body)
                    adapters.add(adapter)
                    stream.write(json.dumps([i, k, decl, arity, body, adapter, addr+16+name if name else None],
                                            separators=(",", ":")) + "\n")
                total += nfuns
        return {"elf": path.name, "sha256": checksum(path), "version": version, "modules": count,
                "functionRecords": total, "directAddresses": len(direct), "adapterAddresses": sorted(adapters),
                "imports": sorted(row[7] for row in elf.symbols if row[6] == "UND"),
                "recordsSha256": checksum(out / f"{path.name}.jsonl")}


def main(native, binaries, output):
    output.mkdir()
    libs = sorted(native.glob("*.so"))
    if not libs:
        raise ValueError("the deployment contains no native libraries")
    data = {"libraries": [inventory(path, output) for path in libs], "executables": {}}
    for name in ("leap-elab", "leap-launch"):
        path = binaries / name
        symbols = subprocess.check_output(["nm", "-D", "--defined-only", path], text=True)
        listing = output / f"{name}.exports"
        listing.write_text(symbols)
        data["executables"][name] = {"sha256": checksum(path), "exportsSha256": checksum(listing),
                                     "kernelSymbols": [s for s in symbols.splitlines()
                                                       if "leap_kernel" in s or "lean_kernel_" in s],
                                     "leapCallExport": any(s.endswith(" leap_call_export")
                                                           for s in symbols.splitlines())}
    (output / "native.json").write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("native", "binaries", "output"):
        parser.add_argument(key, type=Path)
    main(**vars(parser.parse_args()))
