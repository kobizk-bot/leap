import { writeFileSync } from 'node:fs';
const buffer = new ArrayBuffer(8), view = new DataView(buffer);
const bits = x => { view.setFloat64(0, x, true); return view.getBigUint64(0, true).toString(); };
const number = x => { view.setBigUint64(0, x, true); return view.getFloat64(0, true); };
const units = s => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i)).join(',');
const rows = [];
const unary = (op, x, f) => rows.push([op, bits(x), '0', bits(f(x))].join('\t'));
const binary = (op, x, y, f) => rows.push([op, bits(x), bits(y), bits(f(x, y))].join('\t'));
const text = x => rows.push(['string', bits(x), '0', units(String(x))].join('\t'));
const parse = s => rows.push(['parse', units(s), '0', bits(Number(s))].join('\t'));
const specifiedPower = (x, y) => Number.isNaN(y) || y === 0 || Number.isNaN(x) ||
  !Number.isFinite(x) || x === 0 || !Number.isFinite(y) || (x < 0 && !Number.isInteger(y));
const power = (x, y) => rows.push(['pow', bits(x), bits(y), specifiedPower(x, y) ? bits(x ** y) : '-'].join('\t'));
const edge = [0, -0, Number.MIN_VALUE, -Number.MIN_VALUE, 2 ** -1022,
  -(2 ** -1022), Number.MAX_VALUE, -Number.MAX_VALUE, Infinity, -Infinity, NaN,
  0.5, -0.5, 1.5, -1.5, 2.5, -2.5, 1, -1, 2, -2, 3, -3,
  2 ** 31, -(2 ** 31), 2 ** 32, -(2 ** 32), 2 ** 53, -(2 ** 53),
  9007199254740991, -9007199254740991, 1e-7, 1e-6, 1e20, 1e21,
  1.0000000000000002, 1000000000000000100, 0.10000000000000002,
  2.2250738585072014e-308, 2.225073858507201e-308, 5e-324,
  1.7976931348623157e308, 1.2345678901234567];
const unaryOps = { int32: x => x | 0, uint32: x => x >>> 0, round: Math.round,
  floor: Math.floor, ceil: Math.ceil, trunc: Math.trunc, abs: Math.abs, sign: Math.sign,
  not: x => ~x };
const binaryOps = { rem: (x, y) => x % y, shl: (x, y) => x << y,
  shr: (x, y) => x >> y, ushr: (x, y) => x >>> y,
  and: (x, y) => x & y, or: (x, y) => x | y, xor: (x, y) => x ^ y,
  max: Math.max, min: Math.min };
for (const x of edge) {
  text(x);
  for (const [op, f] of Object.entries(unaryOps)) unary(op, x, f);
  for (const y of edge) {
    for (const [op, f] of Object.entries(binaryOps)) binary(op, x, y, f);
    power(x, y);
  }
}
let state = 0x9e3779b97f4a7c15n;
const mask = (1n << 64n) - 1n;
const random = () => {
  state ^= (state << 13n) & mask; state ^= state >> 7n;
  state ^= (state << 17n) & mask; state &= mask;
  return number(state);
};
for (let i = 0; i < 10000; i++) {
  const x = random(), y = random();
  text(x); parse(String(x));
  for (const [op, f] of Object.entries(unaryOps)) unary(op, x, f);
  for (const [op, f] of Object.entries(binaryOps)) binary(op, x, y, f);
  power(x, y);
}
for (const s of ['', ' ', '\t\n\r', '+Infinity', '-Infinity', 'Infinity', 'infinity',
  'NaN', '+', '-', '.', '.0', '1.', '1.e2', '+.5', '-.0', '-0', '00', '01',
  '0x', '0x10', '0Xff', '+0x1', '-0x1', '0o10', '0O777', '0b101', '0B10',
  '0b2', '0o8', '1_000', '1n', '1e', '1e+', '1e-', '1e1.2', '1 2', '0\0',
  '\ud800', '\udfff', '\u180e1', '\u00851', '\u200b1',
  '2.2250738585072011e-308', '2.2250738585072012e-308',
  '2.2250738585072013e-308', '2.2250738585072014e-308',
  '2.4703282292062327208828439643411068618252990130716238221279284125033775363510437593264991818081799618989828234772285886546332835517796989819938739800539093906315035659515570226392290858392449105184435931802849936536152500319370457678249219365623669863658480757001585769269903706311928279558551332927834338409351978015531246597263579574622766465272827220056374006485499977096599470454020828166226237857393450736339007967761930577506740176324673600968951340535537458516661134223766678604162159680461914467291840300530057530849048765391711386591646239524912623653881879636239373280423891018672348497668235089863388587925628302755995657524455507255189313690836254779186948667994968324049705821028513185451396213837722826145437693412532098591327667236328125e-324',
  '1.00000000000000011102230246251565404236316680908203125',
  '1.00000000000000011102230246251565404236316680908203126',
  '1.00000000000000033306690738754696212708950042724609375',
  '9007199254740993', '9007199254740995', '1.7976931348623158e308',
  '1.7976931348623159e308', '1e309', '1e-324', '2e-324', '3e-324',
  '1e999999999999999999999', '-1e-999999999999999999999']) parse(s);
for (const u of [9, 10, 11, 12, 13, 32, 160, 0x1680, ...Array.from({length: 11}, (_, i) => 0x2000+i),
  0x2028, 0x2029, 0x202f, 0x205f, 0x3000, 0xfeff]) parse(String.fromCharCode(u) + '-0.5' + String.fromCharCode(u));
for (let i = 0; i < 2000; i++) {
  const coefficient = BigInt(bits(random()));
  const exponent = i % 700 - 350;
  parse(`${i % 2 ? '-' : '+'}${coefficient}e${exponent}`);
}
// Exact terminating decimals at binary rounding boundaries.
const dyadicDecimal = (n, exponent) => exponent >= 0
  ? (n << BigInt(exponent)).toString()
  : `${n * 5n ** BigInt(-exponent)}e${exponent}`;
for (const raw of [0n, 1n, 2n, 0xfffffffffffffn, 0x10000000000000n,
  0x3fefffffffffffffn, 0x3ff0000000000000n, 0x3ff0000000000001n,
  0x4340000000000000n, 0x7fefffffffffffffn]) {
  const field = Number(raw >> 52n);
  const significand = (raw & ((1n << 52n)-1n)) + (field === 0 ? 0n : 1n << 52n);
  const exponent = (field === 0 ? 1 : field) - 1075;
  const midpoint = significand * 2n + 1n;
  parse(dyadicDecimal(midpoint, exponent - 1));
  parse('-' + dyadicDecimal(midpoint, exponent - 1));
  if (exponent <= 1) parse(`${(midpoint * 5n ** BigInt(1-exponent)) * 10n - 1n}e${exponent - 2}`);
  for (const delta of [-1n, 0n, 1n]) {
    const x = number(raw + delta & mask);
    text(x); parse(String(x));
  }
}
for (let exponent = -1074; exponent <= 1023; exponent++) {
  const x = 2 ** exponent;
  const raw = BigInt(bits(x));
  for (const delta of [-1n, 0n, 1n]) text(number(raw + delta));
}
for (const token of ['0', '123.45', '1_234.5e-1', '0xCA_FE', '0b1010_0101',
  '0o7_77', '9007199254740993', '1e309', '5e-324', '0x20000000000001', '.5']) {
  rows.push(['literal', units(token), '0', bits(Function(`return ${token}`)())].join('\t'));
}
writeFileSync(new URL('./vectors.tsv', import.meta.url), rows.join('\n') + '\n');
console.log(`Node ${process.version}: generated ${rows.length} vectors`);
