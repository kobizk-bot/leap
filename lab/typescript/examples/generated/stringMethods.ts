export function middle(text: string): string {
  return text.slice(1, 3);
}

export function suffix(text: string): string {
  return text.slice(1);
}

export function prefix(text: string, needle: string): boolean {
  return text.startsWith(needle);
}

export function contains(text: string, needle: string): boolean {
  return text.includes(needle);
}

export function locate(text: string, needle: string): number {
  return text.indexOf(needle);
}

/** @ensures result.length === name.length + 2 + String(count).length */
export function label(name: string, count: number): string {
  return `${name}: ${count}`;
}
