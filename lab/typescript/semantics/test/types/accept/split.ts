export function words(line: string): string[] {
  return line.split(' ');
}

export function firstField(csv: string): string | undefined {
  const fields = csv.split(',', 2);
  return fields[0];
}

export function count(text: string, sep: string): number {
  return text.split(sep).length;
}
