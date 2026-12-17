export function stringIterations(text: string): number {
  let count = 0;
  for (let i = 0; i < text.length; i++) count++;
  return count;
}
export function taggedStringIterations(text: string): number {
  let i = 0;
  /** @decreases text.length - i */
  while (i < text.length) i++;
  return i;
}
/** @decreases text.length */
export const recursiveStringSize = (text: string): number => {
  if (text.length === 0) return 0;
  const rest = text.substring(1);
  return 1 + recursiveStringSize(rest);
};
