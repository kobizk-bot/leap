const a: boolean = true;
export { a as flag };
export const b: boolean = false;
export function main(): boolean { return a || b; }
