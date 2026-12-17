export function safeDivide(a: number, b: number): number {
  try {
    if (b === 0) throw "division by zero";
    return a / b;
  } catch (e) {
    return 0;
  } finally {
    a = 0;
  }
}

export function findIndex(xs: readonly number[], x: number): number {
  let found = -1;
  outer: for (let i = 0; i < xs.length; i++) {
    if (xs[i] === x) {
      found = i;
      break outer;
    }
    if (xs[i] < 0) continue;
  }
  return found;
}

export function countdown(n: number): number {
  let steps = 0;
  do {
    n = n - 1;
    steps++;
  } while (n > 0);
  return steps;
}

export function grade(score: number): string {
  let g = "";
  switch (score) {
    case 10:
      g = "perfect";
      break;
    case 0:
      g = "zero";
      break;
    default:
      g = "some";
  }
  return g;
}

export function negativeZero(): boolean {
  const z = -0;
  return z === 0 && 1 / z < 0;
}

export function isNaN(x: number): boolean {
  return x !== x;
}

export function floorHalf(n: number): number {
  return Math.floor(n / 2);
}
