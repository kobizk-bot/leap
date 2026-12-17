export function substringBounds(text: string, start: number, end: number): string {
  return text.substring(start, end);
}
export function lowerString(text: string): string { return text.toLowerCase(); }
export function upperString(text: string): string { return text.toUpperCase(); }
export function nestedString(text: string, needle: string): boolean {
  return text.substring(1).toLowerCase().includes(needle);
}
export function mixedString(text: string): string {
  return text.substring(1, 0).toLowerCase() + text.substring(1);
}

export function sliceNegative(text: string): string { return text.slice(-2); }
export function suffixMarker(text: string): string { return text.toLowerCase() + "!"; }
export function equalCase(text: string): boolean { return text.toLowerCase() === text.toUpperCase(); }

export function sliceBounds(text: string, start: number, end: number): string { return text.slice(start, end); }
