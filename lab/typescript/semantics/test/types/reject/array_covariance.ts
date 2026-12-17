// expect: 7:9: 'animals': type '{ name: string; barks: boolean }[]' is not assignable to type '{ name: string }[]': mutable arrays are invariant; a readonly array type is covariant
interface Animal { name: string }
interface Dog { name: string; barks: boolean }

export function main(): number {
  const dogs: Dog[] = [{ name: "rex", barks: true }];
  const animals: Animal[] = dogs;
  animals.push({ name: "tom" });
  return dogs.length;
}
