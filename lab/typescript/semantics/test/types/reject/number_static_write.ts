// expect: 3:3: cannot assign to property 'isInteger' of type 'typeof Number'
export function main(): void {
  Number.isInteger = (x: unknown): boolean => x === 0;
}
