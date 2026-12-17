export function kebab(s: string): string {
  return s.trim().replaceAll(" ", "-");
}

export function firstChar(s: string): string {
  const c = s.at(0);
  return c === undefined ? "" : c;
}

export function pad(n: number): string {
  return `${n}`.padStart(4, "0") + "|".repeat(2);
}

export function code(s: string): number {
  const p = s.codePointAt(0);
  return p ?? -1;
}

export function join(a: string, b: string): string {
  return a.concat(", ", b).replace(",", ";") + a.charAt(0) + b.trimEnd().trimStart();
}
