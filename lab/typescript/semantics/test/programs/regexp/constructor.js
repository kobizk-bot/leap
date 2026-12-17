// The RegExp constructor, the flag getters, source, flags and toString, RegExp.escape and species.
export function main() {
  const out = [];
  const re = /a\/b/gi;
  out.push(RegExp(re) === re, new RegExp(re) === re, RegExp(re, 'm').flags, new RegExp(re).source, new RegExp('a', undefined).flags);
  out.push(String(new RegExp('/', 'g')), String(new RegExp('[/]')), String(new RegExp('\n')), String(new RegExp('')), String(RegExp()));
  out.push(new RegExp('\\\n').source, new RegExp('a\u2028b').source, new RegExp('\\/').source);
  out.push(/x/dgimsuy.flags, /x/v.flags, /x/.global, /x/y.sticky, /x/s.dotAll, /x/d.hasIndices, /x/u.unicode, /x/v.unicodeSets);
  out.push(RegExp.prototype.flags, RegExp.prototype.source, RegExp.prototype.global, String(RegExp.prototype));
  out.push(Object.prototype.toString.call(/x/), typeof /x/, /x/ instanceof RegExp, Object.getPrototypeOf(/x/) === RegExp.prototype);
  const errors = [];
  for (const [p, f] of [['(', ''], ['a', 'gg'], ['a', 'uv'], ['a', 'z'], ['[b-a]', ''], ['(?<a>.)(?<a>.)', ''], ['\\p{L', 'u'], ['x{2,1}', '']]) {
    try { new RegExp(p, f); errors.push('ok'); } catch (e) { errors.push(e.name); }
  }
  out.push(errors);
  const like = { [Symbol.match]: true, source: 'b+', flags: 'g', constructor: RegExp };
  out.push(String(RegExp(like)), RegExp(like) === like, String(new RegExp(like, 'i')));
  out.push(RegExp.escape('foo.bar'), RegExp.escape('3x'), RegExp.escape('a b,c-d'), RegExp.escape('\n\u2028\ud800'), RegExp.escape('(?<x>)'));
  out.push(RegExp[Symbol.species] === RegExp, RegExp.length, RegExp.name, RegExp.prototype.exec.length, RegExp.prototype[Symbol.replace].name);
  const lastIndex = Object.getOwnPropertyDescriptor(/x/, 'lastIndex');
  out.push(lastIndex.value, lastIndex.writable, lastIndex.enumerable, lastIndex.configurable, Object.keys(/x/));
  class R extends RegExp {
    exec(s) { const m = super.exec(s); if (m) m[0] = m[0].toUpperCase(); return m; }
  }
  const r = new R('b', 'g');
  out.push(r instanceof R, 'abcb'.replace(r, '[$&]'), r.test('b'), 'abc'.split(new R('b')), String(r));
  const frozen = Object.freeze(/a/g);
  let threw;
  try { frozen.exec('a'); } catch (e) { threw = e.name; }
  out.push(threw);
  return out;
}
