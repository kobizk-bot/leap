// match, matchAll and search.
const show = m => m === null ? null : { match: [...m], index: m.index, input: m.input };

export function main() {
  const out = [];
  out.push('a1b22c333'.match(/\d+/g), show('a1b22'.match(/(\d)(\d)?/)), 'abc'.match(/x/g), 'abc'.match(/x/), show('a.c'.match('.')));
  out.push('aaa'.match(/a*?/g), 'abc'.match(/(?:)/g), show('x'.match()), show('null'.match(null)));
  const it = 'a1b22'.matchAll(/(\d)(\d)?/g);
  out.push(Object.prototype.toString.call(it), typeof it.next, it[Symbol.iterator]() === it);
  out.push([...it].map(show), it.next());
  out.push([...'abc'.matchAll('')].map(m => m.index), [...'a.b'.matchAll('.')].map(m => m[0]));
  let threw;
  try { 'a'.matchAll(/a/); } catch (e) { threw = e instanceof TypeError; }
  out.push(threw);
  const re = /b/g;
  re.lastIndex = 3;
  out.push('abcb'.search(re), re.lastIndex, 'abc'.search(/x/), 'abc'.search('c'), 'a.c'.search('.'), 'abc'.search());
  const nonGlobal = /o/;
  const one = nonGlobal[Symbol.matchAll]('foo');
  out.push(one.next().value[0], one.next().done);
  const all = /o/g;
  all.lastIndex = 2;
  out.push([...all[Symbol.matchAll]('foo')].map(m => m.index), all.lastIndex);
  return out;
}
