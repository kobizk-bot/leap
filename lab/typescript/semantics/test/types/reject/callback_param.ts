// expect: 3:14: argument 1: type '(this: unknown, number, number, number[]) => undefined' is not assignable to type '(this: unknown, number, nat, readonly number[]) => unknown': parameter 3: type 'readonly number[]' is not assignable to type 'number[]'; parameters are contravariant
export function grow(xs: number[]): void {
  xs.forEach((x: number, i: number, all: number[]) => {
    if (i === 0) all.push(x);
  });
}
