// Assertions at line boundaries with the m flag, and the dot with and without the s flag.
const all = (r, s) => s.match(r);

export function main() {
  const text = 'one\ntwo\r\nthree\u2028four\u2029five';
  return [
    all(/^\w+$/gm, text), all(/^\w+$/g, text), all(/\w+$/, text), all(/^./gm, text), all(/.+/g, text),
    all(/.+/gs, 'a\nb'), /./.test('\r'), /./.test('\u2028'), /./s.test('\u2029'), /[^]/.test('\n'),
    all(/$/gm, 'a\nb').length, all(/^/gm, 'a\nb\n').length, /a$/.test('a\n'), /a$/m.test('a\n'),
    'x\ny'.replace(/$/gm, ';'), all(/(?<=^|\n)\w/g, 'ab\ncd'),
  ];
}
