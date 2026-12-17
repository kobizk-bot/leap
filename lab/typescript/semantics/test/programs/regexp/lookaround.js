// Lookahead and lookbehind, with captures and backreferences in either direction.
const show = m => m === null ? null : { match: [...m], index: m.index };

export function main() {
  return [
    show(/(?=(a+))/.exec('baaabac')),
    show(/(?=(a+))a*b\1/.exec('baaabac')),
    show(/(.*?)a(?!(a+)b\2c)\2(.*)/.exec('baaabaac')),
    show(/(?<=\$)\d+(\.\d*)?/.exec('cost $10.53')),
    show(/(?<!\$)\b\d+/.exec('$4 5')),
    show(/(?<=(\d+)(\d+))$/.exec('1053')),
    show(/(?<=\1(a))b/.exec('aab')),
    show(/(?<=(?<a>\w){3})f/.exec('abcdef')),
    show(/(?<!abc)\w\w\w/.exec('abcdef')),
    show(/(?<=a(?=b)b)c/.exec('abc')),
    show(/(?<=^|,)\w+/g.exec(',ab')),
    'a1b2c3'.replace(/(?<=\d)/g, '|'),
    'abc'.replace(/(?=)/g, '-'),
    show(/(?=a){2}b/.exec('ab')),
    show(/(?!a)+b/.exec('b')),
  ];
}
