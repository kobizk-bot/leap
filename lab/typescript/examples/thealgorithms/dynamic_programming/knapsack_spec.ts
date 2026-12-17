/**
 * The 0-1 knapsack recurrence over the first `n` items: the larger of the value of taking item
 * `n - 1` and the best value of the others, as `knapsack` evaluates it.
 * @spec
 * @decreases n
 */
export function best(capacity: number, weights: number[], values: number[], n: number): number {
  if (n <= 0) return 0
  const without = best(capacity, weights, values, n - 1)
  if (weights[n - 1] > capacity) return without
  const rest = best(capacity - weights[n - 1], weights, values, n - 1)
  return Math.max(values[n - 1] + rest, without)
}
