export function stringLength(text: string): number {
  return text.length;
}

export function firstUnit(text: string): string {
  if (text.length === 0) return "";
  return text[0];
}
