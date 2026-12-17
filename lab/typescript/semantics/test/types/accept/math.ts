export function hypotenuse(a: number, b: number): number {
  return Math.sqrt(a * a + b * b);
}

export function dice(): number {
  return Math.floor(Math.random() * 6) + 1;
}
