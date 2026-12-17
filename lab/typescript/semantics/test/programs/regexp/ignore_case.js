// Case-insensitive matching: Canonicalize by toUppercase without the u flag, by simple case folding with it.
const t = (r, s) => r.test(s);

export function main() {
  return [
    t(/abc/i, 'ABC'), t(/[a-z]+/i, 'XYZ'), t(/ß/i, 'SS'), t(/ß/i, 'ẞ'), t(/ß/iu, 'ẞ'), t(/ſ/i, 's'), t(/ſ/iu, 's'),
    t(/K/i, 'k'), t(/K/iu, 'k'), t(/K/iu, 'K'), t(/\w/iu, 'ſ'), t(/\w/i, 'ſ'), t(/\W/iu, 'ſ'),
    t(/[^\W]/iu, 'K'), t(/\bſ/iu, 'ſ'), t(/σ/i, 'ς'), t(/Σ/i, 'ς'), t(/σ/iu, 'ς'), t(/[α-ω]/i, 'Ω'),
    t(/[à-ÿ]/i, 'À'), t(/[ΐ]/i, 'ΐ'), t(/[ΐ]/iu, 'ΐ'), t(/ǅ/i, 'ǆ'),
    t(/ǅ/iu, 'Ǆ'), t(/(a)\1/i, 'aA'), t(/(?<x>é)\k<x>/i, 'éÉ'), t(/İ/i, 'i'), t(/ı/i, 'I'), t(/ı/iu, 'I'),
    t(/[^a]/i, 'A'), t(/[^K]/i, 'k'), t(/\u{10400}/iu, '\u{10428}'), t(/[\u{10400}-\u{10410}]/iu, '\u{10430}'),
    t(/ﬀ/i, 'FF'), t(/[a-zA-Z]/i, 'ſ'), t(/[K-Å]/iu, 'k'), t(/\d/i, '٣'),
  ];
}
