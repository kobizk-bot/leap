// expect: 4:17: a function created before 'later' is initialized may read it here
export function main(): number {
  const read = () => later;
  const value = read();
  const later = 1;
  return value;
}
