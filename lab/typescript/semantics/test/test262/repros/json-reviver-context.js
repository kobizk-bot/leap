export function main() {
  return JSON.parse('1', (key, value, context) => context.source);
}
