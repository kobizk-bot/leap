// Character classes, class escapes and the Annex B escapes of patterns without the u flag.
const all = (r, s) => s.match(r);

export function main() {
  return [
    all(/[a-f0-3]+/g, 'face 2023 xyz'), all(/[^aeiou\s]+/g, 'hello world'), all(/[\d-z]+/g, 'a1-z2'),
    all(/[\w-]+/g, 'snake_case and-kebab'), all(/[-a]/g, 'a-b'), all(/[a-]/g, 'a-b'), all(/[]/, 'a'),
    all(/[^]/g, 'a\n'), all(/\W+/g, 'a, b!'), all(/\S+/g, ' a b\tc '), all(/\s+/g, 'a ﻿b　c'),
    all(/\bfoo\b/g, 'foo foobar barfoo foo'), all(/\Boo\B/g, 'foo xoox'), all(/[\b]/, 'a\bb'),
    all(/\cJ/, 'a\nb'), all(/\c1/, '\\c1'), all(/[\c1]/, '\x11'), all(/[\c_]/, '\x1f'), all(/[\c]/, 'c'),
    all(/\0/, 'a\0b'), all(/\07/, '\x07'), all(/\377/, '\xff'), all(/\400/, '\x200'), all(/\8/, '8'),
    all(/[\8]/, '8'), all(/\x4/, 'x4'), all(/\u12/, 'u12'), all(/A\x42/, 'AB'), all(/\a\e\q/, 'aeq'),
    all(/\//, 'a/b'), all(/[\]]/, ']'), all(/\k/, 'k'), all(/[\w-a]/g, 'x-a'), all(/[%--]/g, '%+-'),
    all(/\x7f[\x00-\x1f]/, '\x7f\x01'), all(/\./, 'a.b'),
  ];
}
