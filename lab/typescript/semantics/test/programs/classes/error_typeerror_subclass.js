class InvalidType extends TypeError { get category() { return 'input'; } }
export function main() { const e = new InvalidType('wrong'); return [e.name, e.message, e.category, e instanceof TypeError]; }
