// The v flag: nested classes, set operations and class strings.
const all = (r, s) => s.match(r);

export function main() {
  return [
    all(/[[a-z]--[aeiou]]+/gv, 'programming'), all(/[\w&&[^\d_]]+/gv, 'ab_12cd'), all(/[\q{abc|d}x]/gv, 'abcxd'),
    all(/^[\q{abc|ab|a}]$/v, 'ab'), all(/[\q{abc|ab|a}]+/v, 'abcab'), all(/[\q{}a]/gv, 'ba'), all(/[\q{😀}]/v, '😀'),
    all(/[[a-c][x-z]]/gv, 'bwy'), all(/[^[a-c][x-z]]/gv, 'bwy'), all(/[\d--3]/gv, '1234'),
    all(/[\q{KK}k]/giv, 'kK\u212ak'), all(/[^\q{a}]/v, 'ab'), all(/[a&&a]/v, 'a'), all(/[\-\!]+/v, '-!'),
    all(/[\p{L}--\p{Ll}]/v, 'aB'), all(/[\w--\d]+/giv, 'Ab1'), all(/./gv, '😀a'),
  ];
}
