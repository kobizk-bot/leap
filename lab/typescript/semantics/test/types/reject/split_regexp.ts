// expect: 3:21: regular expressions are unsupported in typed code
export function words(line: string): string[] {
  return line.split(/\s+/);
}
