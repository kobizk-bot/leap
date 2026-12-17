// Capturing groups, named groups, backreferences and duplicate named groups.
const show = m => m === null ? null : { match: [...m], index: m.index, groups: m.groups === undefined ? 'none' : { ...m.groups } };

export function main() {
  return [
    show(/(z)((a+)?(b+)?(c))*/.exec('zaacbbbcac')),
    show(/(a)|(b)/.exec('b')),
    show(/(?<year>\d{4})-(?<month>\d{2})-(?<day>\d{2})/.exec('on 2024-02-29!')),
    show(/(?<x>a)\k<x>/.exec('baab')),
    show(/(a)\1/.exec('aa')),
    show(/\1(a)/.exec('aa')),
    show(/(a)|\1b/.exec('b')),
    show(/(?<a>x)|(?<a>y)/.exec('y')),
    show(/(?:(?<a>x)|(?<a>y))\k<a>/.exec('yy')),
    show(/(?<a>x)|(?<a>y)/.exec('x')),
    show(/(a*)*/.exec('b')),
    show(/(a*)+/.exec('b')),
    show(/(a|ab)(c|bcd)(d*)/.exec('abcd')),
    show(/((a)|b)+/.exec('ab')),
    show(/(?:(a)|b)*/.exec('ab')),
    show(/(\d+)\s\1/.exec('12 12 13')),
    show(/(?<$>a)(?<_b2>b)/.exec('ab')),
    show(/(?<a>.)/.exec('q')),
    show(/(?<π>.)/u.exec('q')),
    show(/(?<𝒜>.)/u.exec('w')),
    show(/(?<\u{1d49c}>.)/.exec('w')),
  ];
}
