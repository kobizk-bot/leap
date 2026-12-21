#!/usr/bin/env python3
"""release/cache-key.py METADATA NAME REV MANIFEST: the key of package NAME at commit REV in the release server's binary
cache of the release whose metadata.json is METADATA (its buildId and baseKey, `leap-elab cache-identity`), MANIFEST
being the package's own lake-manifest.json at REV (an empty file when it has none): the hex digits that `leap cache key`
prints for it and the archive's name holds (leap/src/build/dependency_cache.rs's `key`). The host checks an archive's
key with it without running the release's binary. BLAKE3's derive_key mode, written out here: the host's Python has no
BLAKE3."""
import json
import struct
import sys

IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
PERMUTATION = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
CHUNK_START, CHUNK_END, PARENT, ROOT = 1, 2, 4, 8
DERIVE_KEY_CONTEXT, DERIVE_KEY_MATERIAL = 32, 64
MASK = 0xFFFFFFFF


def rotr(x, n):
    return ((x >> n) | (x << (32 - n))) & MASK


def g(s, a, b, c, d, x, y):
    s[a] = (s[a] + s[b] + x) & MASK
    s[d] = rotr(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & MASK
    s[b] = rotr(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + y) & MASK
    s[d] = rotr(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & MASK
    s[b] = rotr(s[b] ^ s[c], 7)


def compress(cv, block, counter, length, flags):
    """The 16 output words of compressing the 64-byte BLOCK under chaining value CV."""
    m = list(struct.unpack('<16I', block))
    s = cv[:8] + IV[:4] + [counter & MASK, (counter >> 32) & MASK, length, flags]
    for r in range(7):
        g(s, 0, 4, 8, 12, m[0], m[1]); g(s, 1, 5, 9, 13, m[2], m[3])
        g(s, 2, 6, 10, 14, m[4], m[5]); g(s, 3, 7, 11, 15, m[6], m[7])
        g(s, 0, 5, 10, 15, m[8], m[9]); g(s, 1, 6, 11, 12, m[10], m[11])
        g(s, 2, 7, 8, 13, m[12], m[13]); g(s, 3, 4, 9, 14, m[14], m[15])
        m = [m[i] for i in PERMUTATION]
    return [s[i] ^ s[i + 8] for i in range(8)] + [s[i + 8] ^ cv[i] for i in range(8)]


def chunk_output(key, chunk, counter, flags):
    """The last block's compression inputs of CHUNK (at most 1024 bytes), its earlier blocks compressed."""
    blocks = [chunk[i:i + 64] for i in range(0, len(chunk), 64)] or [b'']
    cv = key
    for i, block in enumerate(blocks[:-1]):
        cv = compress(cv, block, counter, 64, flags | (CHUNK_START if i == 0 else 0))[:8]
    last = blocks[-1]
    return cv, last.ljust(64, b'\0'), counter, len(last), flags | (CHUNK_START if len(blocks) == 1 else 0) | CHUNK_END


def subtree(key, data, first, flags, root):
    """The output of the subtree over DATA's chunks from chunk FIRST, as compression inputs."""
    chunks = max(1, (len(data) + 1023) // 1024)
    if chunks == 1:
        return chunk_output(key, data, first, flags)
    left = 1 << ((chunks - 1).bit_length() - 1)
    halves = [subtree(key, data[:left * 1024], first, flags, False), subtree(key, data[left * 1024:], first + left, flags, False)]
    words = sum((compress(*h)[:8] for h in halves), [])
    return key, struct.pack('<16I', *words), 0, 64, flags | PARENT


def blake3(data, key, flags):
    cv, block, counter, length, f = subtree(key, data, 0, flags, True)
    return struct.pack('<8I', *compress(cv, block, counter, length, f | ROOT)[:8])


def derive_key(context, material):
    context_key = list(struct.unpack('<8I', blake3(context.encode(), IV, DERIVE_KEY_CONTEXT)))
    return blake3(material, context_key, DERIVE_KEY_MATERIAL)


def key(build_id, base, package, rev, pinned):
    material = build_id.encode() + base
    for name, r in [(package, rev)] + sorted(pinned):
        for part in (name.encode(), r.encode()):
            material += struct.pack('<Q', len(part)) + part
    return derive_key('leap dependency cache v1', material).hex()


def baseline_key(build_id, base, pins, package, rev, modules):
    """The key of a baseline manifest (dependency_cache.rs's `baseline_key`): MODULES (name, settings, native) and PINS
    (name, revision) sorted, each field length-prefixed and each list counted."""
    field = lambda b: struct.pack('<Q', len(b)) + b
    material = field(build_id.encode()) + base + struct.pack('<Q', len(pins))
    for name, r in sorted(pins):
        material += field(name.encode()) + field(r.encode())
    material += field(package.encode()) + field(rev.encode()) + struct.pack('<Q', len(modules))
    for name, settings, native in sorted(modules):
        material += field(name.encode()) + field(settings.encode()) + field(native.encode())
    return derive_key('leap dependency baseline v1', material).hex()


def pinned(manifest):
    """The git packages a Lake manifest pins: name and revision (dependency_cache.rs's `pinned`)."""
    return [(p['name'], p['rev']) for p in json.loads(manifest).get('packages', [])
            if isinstance(p.get('name'), str) and isinstance(p.get('rev'), str)]


# The vector dependency_cache.rs's test `key_matches_cache_key_py` checks the binary's key against.
VECTOR = (('test-build', bytes([1]) * 32, 'mathlib', 'r1', [('batteries', 'b1'), ('aesop', 'a1')]),
          '75b4caedf709636bf27b93b018e90536272e9fc8cae1b3a327e5303a40b54a33')

# The vector dependency_cache.rs's test `a_baseline_key_is_of_its_inputs` checks the binary's baseline key against.
BASELINE_VECTOR = (('build', bytes([7]) * 32, [('dep', '2' * 40), ('base', '1' * 40)], 'dep', '2' * 40,
                    [('B', '[]', ''), ('A', '{}', 'n')]), '675836fe22c37b19d45bad1e8d5700941a7b4c5c3eaeb93127a446fe98694ec3')

if __name__ == '__main__':
    assert key(*VECTOR[0]) == VECTOR[1], 'cache-key.py: BLAKE3 does not compute the vector'
    assert baseline_key(*BASELINE_VECTOR[0]) == BASELINE_VECTOR[1], 'cache-key.py: BLAKE3 does not compute the baseline vector'
    if sys.argv[1] == '--baseline':
        # --baseline METADATA SPEC: the key of the baseline manifest SPEC (`leap cache pack-baseline`'s PACKAGE.baseline.json)
        # describes, of the release whose metadata.json is METADATA.
        metadata, spec = sys.argv[2:]
        meta, spec = json.load(open(metadata)), json.load(open(spec))
        print(baseline_key(meta['buildId'], bytes.fromhex(meta['baseKey']), [tuple(p) for p in spec['pins']], spec['package'],
                           spec['rev'], [(m['name'], m['settings'], m['native']) for m in spec['modules']]))
        sys.exit(0)
    metadata, package, rev, manifest = sys.argv[1:]
    meta = json.load(open(metadata))
    text = open(manifest).read()
    print(key(meta['buildId'], bytes.fromhex(meta['baseKey']), package, rev, pinned(text) if text.strip() else []))
