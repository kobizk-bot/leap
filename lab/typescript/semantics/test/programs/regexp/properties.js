// Unicode property escapes: General_Category, Script, Script_Extensions and binary properties.
const all = (r, s) => s.match(r);

export function main() {
  const text = 'Ab1 Ωμ ǅ ٣ ー日本語 ・ 😀🎉 ×÷ ‿ ­ ';
  return [
    all(/\p{L}+/gu, text), all(/\p{Lu}/gu, text), all(/\p{Ll}/gu, text), all(/\p{Lt}/u, text), all(/\p{LC}+/gu, text),
    all(/\p{Nd}/gu, text), all(/\p{gc=Number}/gu, text), all(/\p{General_Category=Decimal_Number}/gu, text),
    all(/\p{P}/gu, text), all(/\p{punct}/gu, text), all(/\p{Sm}/gu, text), all(/\p{Cf}/gu, text), all(/\p{Zl}/u, text),
    all(/\p{Script=Greek}+/gu, text), all(/\p{sc=Grek}+/gu, text), all(/\p{sc=Han}+/gu, text),
    all(/\p{scx=Hira}/gu, text), all(/\p{sc=Hira}/gu, text), all(/\p{Script_Extensions=Kana}/gu, text),
    all(/\p{Emoji_Presentation}/gu, text), all(/\p{Extended_Pictographic}/gu, text), all(/\p{EPres}/gu, text),
    all(/\p{ASCII}+/gu, text).length, all(/\P{ASCII}+/gu, text).length, /\p{Any}/u.test('\u{10ffff}'),
    /\p{Assigned}/u.test('͸'), /\p{Alphabetic}/u.test('ǅ'), /\p{White_Space}/u.test('　'),
    /\p{ID_Start}/u.test('$'), /\p{Lowercase}/u.test('ª'), /\p{Uppercase}/u.test('Ⓐ'), /\p{Math}/u.test('∑'),
    /\p{Changes_When_NFKC_Casefolded}/u.test('Å'), /\p{Bidi_Mirrored}/u.test('('), /\p{sc=Zzzz}/u.test('͸'),
    /\p{scx=Zyyy}/u.test('ー'), /\p{sc=Zyyy}/u.test('ー'), /\p{Lu}/iu.test('a'), /\P{Lu}/iu.test('A'),
    /[^\P{Lu}]/iu.test('a'), /\p{Lu}/iv.test('a'), /\P{Lu}/iv.test('A'), /[\p{Ll}--[a-z]]/v.test('é'),
    /\p{L}/.test('p{L}'), all(/[\p{N}\p{L}]+/gu, 'x1 y2'),
  ];
}
