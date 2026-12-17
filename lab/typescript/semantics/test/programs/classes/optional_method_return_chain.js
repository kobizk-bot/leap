const service = { value: 7, load() { return {name: this.value}; } };
export function main() { return [service?.load().name, service.load?.().name, service.missing?.().name]; }
