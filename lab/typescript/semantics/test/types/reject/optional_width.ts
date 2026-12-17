// expect: 3:10: type '{ x: number }' is not assignable to type '{ x: number; label?: string }': property 'label' is missing; an object type may forget properties but not add optional ones
export function widen(q: { x: number }): { x: number; label?: string } {
  return q;
}
