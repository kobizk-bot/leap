export function main() { return [Promise.length, Promise.prototype.then.length, Promise[Symbol.species] === Promise, Object.prototype.toString.call(Promise.resolve())]; }
