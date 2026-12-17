// Pattern modifiers: (?ims-ims:…) groups.
const t = (r, s) => r.test(s);

export function main() {
  return [
    t(/(?i:a)b/, 'Ab'), t(/(?i:a)b/, 'AB'), t(/(?-i:a)b/i, 'aB'), t(/(?-i:a)b/i, 'AB'), t(/(?m:^b)/, 'a\nb'),
    t(/^b/, 'a\nb'), t(/(?s:.)/, '\n'), t(/(?s-i:a.)/i, 'a\n'), t(/(?i:\w)/u, 'ſ'), t(/(?i:[a-z])/, 'Q'),
    t(/(?i:\b)\u017f/u, '\u017f'), t(/(?i:(?-i:a)a)/, 'aA'), t(/(?i:(?-i:a)a)/, 'Aa'), t(/(?i-ms:a.)/ms, 'A\n'),
    t(/(?i:a)\1(b)/, 'ab'), t(/(?i:(a))\1/, 'aA'), t(/(a)(?i:\1)/, 'aA'),
  ];
}
