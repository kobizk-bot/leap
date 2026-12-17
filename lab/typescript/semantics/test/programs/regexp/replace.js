// replace and replaceAll: GetSubstitution and functional replacements.
export function main() {
  const out = [];
  out.push('John Smith'.replace(/(\w+)\s(\w+)/, '$2, $1'), 'aaa'.replace(/a/g, '$&$&'), 'abc'.replace(/b/, "[$`|$'|$$|$]"));
  out.push('abc'.replace(/(b)/, '$01$1$10$2$0'), 'abcdefghijkl'.replace(/(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)(k)/, '$11-$10-$1-$110-$01'));
  out.push('2024-02-29'.replace(/(?<y>\d+)-(?<m>\d+)-(?<d>\d+)/, '$<d>.$<m>.$<y> $<none>|$<'), 'ab'.replace(/(?<x>a)/, '$<x'));
  out.push('ab'.replace(/(a)/, '$<x>'), 'abc'.replace(/(x)?b/, '[$1]'), 'abc'.replace('b', '$&$&$`$\''), 'aaa'.replace('a', '$$'));
  out.push('a.b.c'.replaceAll('.', '-'), 'a.b.c'.replaceAll(/\./g, '$&$&'), 'xxx'.replaceAll('', '_'), 'abc'.replaceAll('', '$`'));
  const args = [];
  out.push('a1b22'.replace(/(?<d>\d)(\d)?/g, (...a) => { args.push(a.slice(0, -1).concat([{ ...a[a.length - 1] }])); return '#'; }));
  out.push(args);
  out.push('abc'.replace('b', (m, p, s) => `${m}:${p}:${s}`), 'aXbXc'.replaceAll('X', (m, p) => p));
  out.push('aaa'.replace(/a*?/g, '-'), 'abc'.replace(/x*/g, '-'), 'test'.replace(/t$/, 'T'), 'a+b'.replace('+', '$&'));
  let threw;
  try { 'a'.replaceAll(/a/, 'b'); } catch (e) { threw = e instanceof TypeError; }
  out.push(threw);
  const re = /o/g;
  re.lastIndex = 2;
  out.push('foo boo'.replace(re, '0'), re.lastIndex);
  const sticky = /o/y;
  out.push('foo'.replace(sticky, '0'), sticky.lastIndex);
  sticky.lastIndex = 1;
  out.push('foo'.replace(sticky, '0'), sticky.lastIndex);
  out.push('x'.replace(/x/, { toString() { return '$&!'; } }));
  return out;
}
