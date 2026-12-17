class Singleton { private constructor() {} static create(): Singleton { return new Singleton(); } read(): number { return 1; } }
export function main() { return Singleton.create().read(); }
