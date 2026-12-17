// exec and test: lastIndex with the g and y flags, the match array's properties.
const show = m => m === null ? null : { match: [...m], index: m.index, input: m.input, groups: m.groups, keys: Object.keys(m) };

export function main() {
  const out = [];
  const g = /a(b)?/g;
  const s = 'xab a ab';
  out.push(show(g.exec(s)), g.lastIndex, show(g.exec(s)), g.lastIndex, show(g.exec(s)), g.lastIndex, show(g.exec(s)), g.lastIndex);
  const y = /a/y;
  out.push(y.test('ba'), y.lastIndex);
  y.lastIndex = 1;
  out.push(y.test('ba'), y.lastIndex, y.test('ba'), y.lastIndex);
  const plain = /o/;
  plain.lastIndex = 5;
  out.push(show(plain.exec('foo')), plain.lastIndex);
  const lastIndexObject = /b/g;
  lastIndexObject.lastIndex = { valueOf() { out.push('valueOf'); return 2; } };
  out.push(show(lastIndexObject.exec('abcb')), lastIndexObject.lastIndex);
  const beyond = /x*/g;
  beyond.lastIndex = 10;
  out.push(beyond.exec('xx'), beyond.lastIndex);
  out.push(show(/(?:)/.exec('')), /$/.test(''), /^$/.test('a'));
  out.push(/a/.test({ toString() { return 'cat'; } }), show(/undefined/.exec()));
  return out;
}
