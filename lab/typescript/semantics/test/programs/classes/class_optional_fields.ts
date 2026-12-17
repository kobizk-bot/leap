class Config { label?: string; retries?: number = 3; }
export function main() { const c = new Config(); return [c.label, c.retries, Object.keys(c)]; }
