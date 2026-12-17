class Service { value!: number; initialize(value: number): void { this.value = value; } }
export function main() { const s = new Service(); s.initialize(7); return [s.value, Object.keys(s)]; }
