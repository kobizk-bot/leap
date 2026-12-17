import assert from 'node:assert/strict';

assert.equal(Number(process.versions.node.split('.')[0]), 26, 'Node 26 is required');
const counts = new Map();
const units = s => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i));
const emit = (kind, data) => {
  counts.set(kind, (counts.get(kind) ?? 0) + 1);
  process.stdout.write(`${JSON.stringify({ kind, ...data })}\n`);
};
const found = i => i < 0 ? null : i;
let seed = 0x513AC09;
const random = n => {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed % n;
};
const scalar = () => {
  let n = random(0x110000 - 0x800);
  if (n >= 0xD800) n += 0x800;
  return String.fromCodePoint(n);
};
const texts = ['', 'ASCII', '\0', 'é水', 'a😀b𝄞', '\uD7FF\uE000\uFFFF',
  '\u{10000}\u{10FFFF}', '👨‍👩‍👧‍👦', 'e\u0301'];
for (let i = 0; i < 200; i++) {
  texts.push(Array.from({ length: random(12) }, scalar).join(''));
}
for (const text of texts) emit('encode', { text, expected: units(text) });
const strings = ['', 'a', 'b', 'aa', 'ab', 'aba', 'abababa', '\0', 'a\0b', '😀',
  'a😀b😀', '\uD7FF', '\uD800', '\uDBFF', '\uDC00', '\uDFFF', '\uE000',
  '\uFFFF', '\uD800x\uDC00', '\uD800\uD800\uDC00\uDC00', '\u{10FFFF}'];
for (let i = 0; i < 100; i++) {
  strings.push(String.fromCharCode(...Array.from({ length: random(10) }, () => random(65536))));
}
for (const s of strings) {
  emit('decode', { s: units(s), expected: s.toWellFormed() });
  emit('codePoints', { s: units(s), expected: Array.from(s, c => c.codePointAt(0)) });
  for (let position = 0; position <= s.length + 1; position++) {
    const cp = s.codePointAt(position);
    emit('codePointAt', { s: units(s), position, expected: cp === undefined ? null : {
      codePoint: cp, codeUnitCount: cp > 65535 ? 2 : 1,
      isUnpairedSurrogate: cp >= 0xD800 && cp <= 0xDFFF,
    } });
    emit('codeUnitAt', { s: units(s), position,
      expected: position < s.length ? s.charCodeAt(position) : null });
  }
  for (let start = 0; start <= s.length + 1; start++) {
    for (let stop = 0; stop <= s.length + 1; stop++) {
      emit('substring', { s: units(s), start, stop, expected: units(s.slice(start, Math.max(start, stop))) });
    }
  }
}
for (const s of strings) {
  for (const t of strings) emit('compare', { s: units(s), t: units(t), expected: s < t });
}
const needles = ['', 'a', 'b', 'aba', '😀', '\uD800', '\uDC00', '\0', 'longer than haystack'];
for (const s of strings) {
  for (const search of [...needles, s, s.slice(1, 3)]) {
    for (let position = 0; position <= s.length + 2; position++) {
      emit('search', { s: units(s), search: units(search), position,
        indexOf: position > s.length ? null : found(s.indexOf(search, position)),
        lastIndexOf: found(s.lastIndexOf(search, position)),
        includes: s.includes(search, position), startsWith: s.startsWith(search, position),
        endsWith: s.endsWith(search, position) });
    }
  }
}
const whitespace = [0x0009, 0x000B, 0x000C, 0xFEFF, 0x0020, 0x00A0, 0x1680,
  0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007, 0x2008,
  0x2009, 0x200A, 0x202F, 0x205F, 0x3000, 0x000A, 0x000D, 0x2028, 0x2029];
const nativeWhitespace = [];
for (let n = 0; n < 65536; n++) {
  if (String.fromCharCode(n).trim() === '') nativeWhitespace.push(n);
}
assert.deepEqual([...whitespace].sort((a, b) => a - b), nativeWhitespace);
emit('whitespace', { expected: nativeWhitespace });
const allWhitespace = String.fromCharCode(...whitespace);
const trimInputs = [...whitespace, 0x0085, 0x180E, 0x200B, 0x2060, 0xD800, 0xDC00]
  .flatMap(n => {
    const c = String.fromCharCode(n);
    return [c, `${c}x${c}`, `${c}😀${c}`, ` ${c} x ${c} `];
  });
trimInputs.push(allWhitespace, `${allWhitespace}x${allWhitespace}`, `${allWhitespace}a b${allWhitespace}`);
for (const s of trimInputs) {
  emit('trim', { s: units(s), trim: units(s.trim()),
    trimStart: units(s.trimStart()), trimEnd: units(s.trimEnd()) });
}
const keys = ['0', '01', '4294967294', '4294967295', '-0', '1e3', '', '00', '1', '10',
  '+1', '-1', '1.0', '1_000', ' 1', '1 ', '٠', '１', '\uD800', '9007199254740991'];
for (let i = 0; i < 200; i++) keys.push(String(random(0x100000000)));
for (const s of keys) {
  const n = Number(s);
  emit('arrayIndex', { s: units(s), expected:
    Number.isInteger(n) && n >= 0 && n < 0xFFFFFFFF && String(n) === s ? n : null });
}
const naturals = [0n, 1n, 9n, 10n, 1000n, 4294967294n, 4294967295n, 9007199254740991n,
  9007199254740992n, 10n ** 100n];
for (let i = 0; i < 200; i++) naturals.push(BigInt(random(0x100000000)));
for (const n of naturals) emit('ofNat', { n: n.toString(), expected: units(n.toString()) });
for (let i = 0; i < strings.length; i++) {
  const s = strings[i], t = strings[(i * 17) % strings.length];
  emit('append', { s: units(s), t: units(t), expected: units(s + t) });
}
process.stderr.write(`${JSON.stringify(Object.fromEntries(counts))}\n`);
process.stderr.write(`${[...counts.values()].reduce((a, b) => a + b, 0)} vectors\n`);
