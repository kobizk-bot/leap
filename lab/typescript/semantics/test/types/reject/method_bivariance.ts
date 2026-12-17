// expect: 7:22: property 'handle': type '(this: unknown, { name: string; barks: boolean }) => boolean' is not assignable to type '(this: unknown, { name: string }) => boolean': parameter 1: type '{ name: string }' is not assignable to type '{ name: string; barks: boolean }'; parameters are contravariant
interface Animal { name: string }
interface Dog { name: string; barks: boolean }
interface Handler { handle(a: Animal): boolean }

export function main(): boolean {
  const h: Handler = { handle(d: Dog): boolean { return d.barks; } };
  return h.handle({ name: "tom" });
}
