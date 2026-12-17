class ValidationError extends Error { constructor(message) { super(message); this.name = 'ValidationError'; } }
export function main() { const e = new ValidationError('bad input'); return [e.toString(), e instanceof Error, e instanceof ValidationError]; }
