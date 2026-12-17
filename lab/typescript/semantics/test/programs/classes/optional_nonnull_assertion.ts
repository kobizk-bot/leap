export function main() { const o: {read?: () => {value: number}} = {read: () => ({value: 6})}; return o?.read!().value; }
