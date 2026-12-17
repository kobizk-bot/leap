/** @ensures same(result, b - a) */
export function pairDifference(a: number, b: number): number {
  const p: [number, number] = [a, b];
  const [x, y] = p;
  return y - p[0];
}

export function firstEdge(edges: [number, number][]): number {
  if (edges.length === 0) return 0;
  const [vertex, weight] = edges[0];
  return weight + edges[0][0] - vertex;
}

export function labelled(n: number, label: string): string {
  const entry: [number, string] = [n, label];
  return entry[1];
}
