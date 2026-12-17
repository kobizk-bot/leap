// Greedy and lazy quantifiers, bounds and the empty check.
const all = (r, s) => s.match(r);

export function main() {
  return [
    all(/a*?/, 'aaa'), all(/a+?/, 'aaa'), all(/a??b/, 'ab'), all(/a{2}/g, 'aaaaa'),
    all(/a{2,}/, 'aaaaa'), all(/a{2,3}?/, 'aaaaa'), all(/a{0}/, 'a'), all(/(?:ab){2,3}/, 'ababababab'),
    all(/\d{3}(?=\d)/g, '1234567'), all(/x{,2}/, 'x{,2}'), all(/a{/, 'a{'), all(/}/, '}'), all(/]/, ']'),
    all(/(a?)*/, 'aa'), all(/(?:a|b?)+/, 'ab'), all(/(a|)+/, 'aa'), all(/(?:(?=a))*a/, 'a'),
    /(a{2,1000000000})/.test('a'), /a{9007199254740993}/.test(''),
    all(/(?:a*)*b/, 'aaab'), all(/(a+|b+)*c/, 'abbac'), all(/[a-c]+?d/g, 'abcd bd'),
  ];
}
