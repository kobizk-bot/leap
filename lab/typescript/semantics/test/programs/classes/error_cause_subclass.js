class RequestError extends Error { constructor(message, cause) { super(message, {cause}); this.code = 400; } }
export function main() { const e = new RequestError('bad', 'input'); return [e.message, e.cause, e.code]; }
