// es-toolkit's string functions (toss/es-toolkit c70e15e), their regular expressions verbatim.
const htmlEscapes: Record<string, string> = { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' };
const htmlUnescapes: Record<string, string> = { '&amp;': '&', '&lt;': '<', '&gt;': '>', '&quot;': '"', '&#39;': "'" };

function escape(str: string): string {
  return str.replace(/[&<>"']/g, match => htmlEscapes[match]);
}

function unescape(str: string): string {
  return str.replace(/&(?:amp|lt|gt|quot|#(0+)?39);/g, match => htmlUnescapes[match] || "'");
}

function escapeRegExp(str: string): string {
  return str.replace(/[\\^$.*+?()[\]{}|]/g, '\\$&');
}

const rsAstralRange = '\\ud800-\\udfff';
const rsComboMarksRange = '\\u0300-\\u036f';
const reComboHalfMarksRange = '\\ufe20-\\ufe2f';
const rsComboSymbolsRange = '\\u20d0-\\u20ff';
const rsComboRange = rsComboMarksRange + reComboHalfMarksRange + rsComboSymbolsRange;
const rsDingbatRange = '\\u2700-\\u27bf';
const rsLowerRange = 'a-z\\xdf-\\xf6\\xf8-\\xff';
const rsMathOpRange = '\\xac\\xb1\\xd7\\xf7';
const rsNonCharRange = '\\x00-\\x2f\\x3a-\\x40\\x5b-\\x60\\x7b-\\xbf';
const rsPunctuationRange = '\\u2000-\\u206f';
const rsSpaceRange =
  ' \\t\\x0b\\f\\xa0\\ufeff\\n\\r\\u2028\\u2029\\u1680\\u180e\\u2000\\u2001\\u2002\\u2003\\u2004\\u2005\\u2006\\u2007\\u2008\\u2009\\u200a\\u202f\\u205f\\u3000';
const rsUpperRange = 'A-Z\\xc0-\\xd6\\xd8-\\xde';
const rsVarRange = '\\ufe0e\\ufe0f';
const rsBreakRange = rsMathOpRange + rsNonCharRange + rsPunctuationRange + rsSpaceRange;
/** Used to compose unicode capture groups. */
const rsApos = "['’]";
const rsBreak = `[${rsBreakRange}]`;
const rsCombo = `[${rsComboRange}]`;
const rsDigits = '\\d+';
const rsDingbat = `[${rsDingbatRange}]`;
const rsLower = `[${rsLowerRange}]`;
const rsMisc = `[^${rsAstralRange}${rsBreakRange}${rsDigits}${rsDingbatRange}${rsLowerRange}${rsUpperRange}]`;
const rsFitz = '\\ud83c[\\udffb-\\udfff]';
const rsModifier = `(?:${rsCombo}|${rsFitz})`;
const rsNonAstral = `[^${rsAstralRange}]`;
const rsRegional = '(?:\\ud83c[\\udde6-\\uddff]){2}';
const rsSurrPair = '[\\ud800-\\udbff][\\udc00-\\udfff]';
const rsUpper = `[${rsUpperRange}]`;
const rsZWJ = '\\u200d';
/** Used to compose unicode regexes. */
const rsMiscLower = `(?:${rsLower}|${rsMisc})`;
const rsMiscUpper = `(?:${rsUpper}|${rsMisc})`;
const rsOptContrLower = `(?:${rsApos}(?:d|ll|m|re|s|t|ve))?`;
const rsOptContrUpper = `(?:${rsApos}(?:D|LL|M|RE|S|T|VE))?`;
const reOptMod = `${rsModifier}?`;
const rsOptVar = `[${rsVarRange}]?`;
const rsOptJoin = `(?:${rsZWJ}(?:${[rsNonAstral, rsRegional, rsSurrPair].join('|')})${rsOptVar}${reOptMod})*`;
const rsOrdLower = '\\d*(?:1st|2nd|3rd|(?![123])\\dth)(?=\\b|[A-Z_])';
const rsOrdUpper = '\\d*(?:1ST|2ND|3RD|(?![123])\\dTH)(?=\\b|[a-z_])';
const rsSeq = rsOptVar + reOptMod + rsOptJoin;
const rsEmoji = `(?:${[rsDingbat, rsRegional, rsSurrPair].join('|')})${rsSeq}`;
/** Used to detect strings that need a more robust regexp to match words. */
const reHasUnicodeWord = /[a-z][A-Z]|[A-Z]{2}[a-z]|[0-9][a-zA-Z]|[a-zA-Z][0-9]|[^a-zA-Z0-9 ]/;
/** Used to match words composed of alphanumeric characters. */
const reAsciiWord = /[^\x00-\x2f\x3a-\x40\x5b-\x60\x7b-\x7f]+/g;
let reUnicodeWord: RegExp | undefined;
/** Used to match complex or compound words. */
function getUnicodeWordPattern(): RegExp {
  if (reUnicodeWord == null) {
    reUnicodeWord = RegExp(
      [
        `${rsUpper}?${rsLower}+${rsOptContrLower}(?=${[rsBreak, rsUpper, '$'].join('|')})`,
        `${rsMiscUpper}+${rsOptContrUpper}(?=${[rsBreak, rsUpper + rsMiscLower, '$'].join('|')})`,
        `${rsUpper}?${rsMiscLower}+${rsOptContrLower}`,
        `${rsUpper}+${rsOptContrUpper}`,
        rsOrdUpper,
        rsOrdLower,
        rsDigits,
        rsEmoji,
      ].join('|'),
      'g'
    );
  }
  return reUnicodeWord;
}
/**
 * Splits `string` into words with lodash's own word patterns, so that `words` and the case
 * functions match lodash exactly on every engine.
 *
 * @param string - The string to split.
 * @returns The words of `string`.
 */

function lodashWords(string: string): string[] {
  const pattern = reHasUnicodeWord.test(string) ? getUnicodeWordPattern() : reAsciiWord;
  const matched = string.match(pattern);
  return matched == null ? [] : Array.from(matched);
}

const regexIsDeepProp = /\.|\[(?:[^[\]]*|(["'])(?:(?!\1)[^\\]|\\.)*?\1)\]/;
const regexIsPlainProp = /^\w*$/;
const IS_UNSIGNED_INTEGER = /^(?:0|[1-9]\d*)$/;
const HEX_COLOR_REGEX = /^[0-9a-fA-F]{3}$|^[0-9a-fA-F]{6}$/;
const esTemplateRegExp = /\$\{([^\\}]*(?:\\.[^\\}]*)*)\}/g;
const unEscapedRegExp = /['\n\r\u2028\u2029\\]/g;
const defaultInterpolateRegExp = /<%=([\s\S]+?)%>/g;

export function main() {
  const escaped = escape('<a href="x">Tom & Jerry\'s</a>');
  return [
    escaped, unescape(escaped), unescape('&#039; &#0039; &#39;'), escapeRegExp('[es-toolkit](https://es-toolkit.dev/)'),
    new RegExp(escapeRegExp('a.b*c')).test('xa.b*cx'), lodashWords('fred, barney, & pebbles'), lodashWords('camelCaseHTTPRequest2nd'),
    lodashWords('LETTERS_with-dashes and 1st 22ND'), lodashWords('XMLHttpRequest'), lodashWords("don't stop"), lodashWords('ÀBÇ déjà'),
    ['a', 'a.b', 'a[0]', 'a["b.c"]', '_x', ''].map(k => regexIsPlainProp.test(k) || !regexIsDeepProp.test(k)),
    ['0', '01', '10', '-1', '1.5'].map(k => IS_UNSIGNED_INTEGER.test(k)), ['fff', 'ffff', '00ff00', 'gg0000'].map(h => HEX_COLOR_REGEX.test(h)),
    'Hi ${name}, ${a\\}b}!'.replace(esTemplateRegExp, (_, e) => `<${e}>`), "it's\n".replace(unEscapedRegExp, c => '\\' + c.charCodeAt(0)),
    '<%= a %> and <%=b%>'.replace(defaultInterpolateRegExp, (_, v) => v.trim().toUpperCase()),
  ];
}
