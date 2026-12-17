// The d flag: match indices.
const show = m => m === null ? null : { indices: [...m.indices], groups: m.indices.groups === undefined ? 'none' : { ...m.indices.groups }, keys: Object.keys(m) };

export function main() {
  return [
    show(/a(b)?(c)/d.exec('xac')), show(/(?<first>\w)(?<second>\w)?/d.exec(' a')), show(/😀(.)/du.exec('a😀b')),
    show(/(?<n>a)|(?<n>b)/d.exec('b')), show(/(?<n>a)|(?<n>b)/d.exec('a')), show(/x/d.exec('y')),
    'aXbX'.replace(/X/dg, (m, p) => p),
  ];
}
