// split with a regular expression: captures, limits and empty matches.
export function main() {
  return [
    'a, b ,c'.split(/\s*,\s*/), 'a1b2c3'.split(/\d/), 'a1b2c3'.split(/(\d)/), 'abc'.split(/(?:)/), 'abc'.split(/(?:)/, 2),
    ''.split(/x/), ''.split(/(?:)/), 'test'.split(/(t)?/), 'A<B>bold</B>and<CODE>coded</CODE>'.split(/<(\/)?([^<>]+)>/),
    'ab'.split(/a*?/), 'ab'.split(/a*/), 'abc'.split(/b/y), 'a,b,c'.split(/,/, 0), 'a,b,c'.split(/,/, -1),
    'a,b,c'.split(/,/, 2), 'x--y'.split(/-/), 'one two'.split(/(\s)/, 2), 'aXbxc'.split(/x/i), '😀😀'.split(/(?:)/u),
  ];
}
