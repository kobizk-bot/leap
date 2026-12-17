class DomainError extends Error {}
export function main() { const e = new DomainError('domain'); return [e.message, e instanceof DomainError, e instanceof Error]; }
