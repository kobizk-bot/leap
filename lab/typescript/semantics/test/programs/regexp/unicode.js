// The u flag: code points, surrogate pairs, escapes and string indices.
const show = m => m === null ? null : { match: [...m], index: m.index };

export function main() {
  const s = 'a😀b';
  const g = /./gu;
  const indices = [];
  let m;
  while ((m = g.exec(s)) !== null) indices.push([m[0], m.index, g.lastIndex]);
  const empty = /(?:)/gu;
  const steps = [];
  while (empty.lastIndex <= s.length && steps.length < 6) {
    const r = empty.exec(s);
    steps.push(r.index);
    if (empty.lastIndex === r.index) empty.lastIndex += s.codePointAt(r.index) > 0xffff ? 2 : 1;
  }
  const middle = /\udc00/u;
  const sticky = /./yu;
  sticky.lastIndex = 2;
  return [
    indices, steps, show(/^.$/u.exec('😀')), show(/^.$/.exec('😀')), show(/\u{1F600}/u.exec(s)),
    show(/😀/u.exec(s)), show(/[😀]/u.exec(s)), show(/[😀]/.exec(s)),
    show(middle.exec('𐀀')), show(/\udc00/.exec('𐀀')), show(/[😀-😂]/u.exec('😁')),
    show(sticky.exec('😀x😀')), sticky.lastIndex, '😀😀'.split(/(?:)/u), '😀😀'.split(''), '😀😀'.replace(/(?:)/gu, '-'),
    '😀😀'.replace(/(?:)/g, '-').length, show(/\S/u.exec('😀')), show(/\W/u.exec('😀')),
    show(/[^a]/u.exec('😀')), show(/\p/.exec('p')), [...'a😀'.matchAll(/(?:)/gu)].map(m => m.index),
    show(/\u{61}/.exec('u'.repeat(61))), show(/\u{2}/u.exec('\u0002')),
  ];
}
