// es-toolkit's words and the case conversions built on it (toss/es-toolkit c70e15e), verbatim; the
// case conversions of ASCII text, as toLowerCase and toUpperCase are modelled there.
const CASE_SPLIT_PATTERN =
  /\p{Lu}?\p{Ll}+|[0-9]+|\p{Lu}+(?!\p{Ll})|\p{Emoji_Presentation}|\p{Extended_Pictographic}|\p{L}+/gu;

function words(str: string): string[] {
  return Array.from(str.match(CASE_SPLIT_PATTERN) ?? []);
}

function capitalize<T extends string>(str: T): Capitalize<T> {
  return (str.charAt(0).toUpperCase() + str.slice(1).toLowerCase()) as Capitalize<T>;
}

function camelCase(str: string): string {
  const words = getWords(str);
  if (words.length === 0) {
    return '';
  }
  const [first, ...rest] = words;
  return `${first.toLowerCase()}${rest.map(word => capitalize(word)).join('')}`;
}

function kebabCase(str: string): string {
  const words = getWords(str);
  return words.map(word => word.toLowerCase()).join('-');
}

function snakeCase(str: string): string {
  const words = getWords(str);
  return words.map(word => word.toLowerCase()).join('_');
}

const getWords = words;

export function main() {
  const ascii = ['camelCase', 'some whitespace', 'hyphen-text', 'HTTPRequest', 'XMLHttpRequest2', 'foo_bar__baz', '  leading', 'a1b2 C3'];
  const unicode = ['emoji🙂Test', 'déjàVu Ωmega', 'ǅungla ÀÉ', '🇫🇷flag', '日本語テキスト'];
  return [ascii.map(s => [words(s), camelCase(s), kebabCase(s), snakeCase(s)]), unicode.map(words)];
}
