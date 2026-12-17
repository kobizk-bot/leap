class Registry { private static count = 0; public static next(): number { return ++this.count; } protected static label = 'registry'; }
export function main() { return [Registry.next(), Registry.next()]; }
