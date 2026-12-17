import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

// The upstream checkout is deliberately kept outside this repository.
const ts = createRequire(new URL('../../parse/package.json', import.meta.url))('typescript');
const upstream = process.argv[2];
assert.equal(process.argv.length, 3, 'usage: node thealgorithms/check.mjs UPSTREAM_CHECKOUT');
const commit = '19b4ced86c99815f142d4a46a028f55487b8038a';
assert.equal(execFileSync('git', ['-C', upstream, 'rev-parse', 'HEAD'], { encoding: 'utf8' }).trim(), commit);
const here = dirname(fileURLToPath(import.meta.url));
const examples = dirname(here);
const temporary = mkdtempSync(join(examples, '.thealgorithms-check-'));

function runLean(source) {
  const leanFile = join(temporary, 'Check.lean');
  writeFileSync(leanFile, source);
  const run = spawnSync('lake', ['env', 'lean', '-j1', '-M14336', leanFile], {
    cwd: examples, encoding: 'utf8', timeout: 3_600_000,
  });
  assert.equal(run.error, undefined);
  assert.equal(run.signal, null);
  return { status: run.status, output: run.stdout + run.stderr };
}

const blocked = [
  ['counting_sort.ts', 'verification supports numbers, Booleans, strings, records, pairs of primitives, arrays of these and arrays of arrays, not any'],
  ['cycle_sort.ts', 'cannot find a measure for this loop; add a @decreases tag'],
];

try {
  for (const file of ['TheAlgorithms/LinearSearch.lean', 'TheAlgorithms/MergeSort.lean', 'TheAlgorithms/CalculateMean.lean', 'TheAlgorithms/AbsoluteValue.lean', 'TheAlgorithms/HammingDistance.lean', 'TheAlgorithms/Signum.lean']) {
    const accepted = runLean(readFileSync(join(examples, file), 'utf8'));
    assert.equal(accepted.status, 0, accepted.output);
    assert.equal(accepted.output.trim(), '', `${file}: accepted proofs must be warning-free`);
  }
  console.log('Verified semantic links and contracts: linearSearch, mergeSort, calculateMean, absoluteValue, hammingDistance, signum');
  for (const file of ['TheAlgorithms/Heap.lean', 'TheAlgorithms/Stack.lean']) {
    const accepted = runLean(readFileSync(join(examples, file), 'utf8'));
    assert.equal(accepted.status, 0, accepted.output);
    assert.equal(accepted.output.trim(), '', `${file}: accepted proofs must be warning-free`);
  }
  console.log('Verified class contracts: MinHeap, Stack, ArrayQueue');
  {
    const accepted = runLean(readFileSync(join(examples, 'TheAlgorithms/Knapsack.lean'), 'utf8'));
    assert.equal(accepted.status, 0, accepted.output);
    assert.equal(accepted.output.trim(), '', 'TheAlgorithms/Knapsack.lean: accepted proofs must be warning-free');
  }
  console.log('Verified semantic links, contracts and optimality: knapsack');
  {
    const accepted = runLean(readFileSync(join(examples, 'TheAlgorithms/BellmanFord.lean'), 'utf8'));
    assert.equal(accepted.status, 0, accepted.output);
    assert.equal(accepted.output.trim(), '', 'TheAlgorithms/BellmanFord.lean: accepted proofs must be warning-free');
  }
  console.log('Verified semantic link and shortest walks or negative cycles: bellmanFord');
  {
    const accepted = runLean(readFileSync(join(examples, 'TheAlgorithms/QuickSort.lean'), 'utf8'));
    assert.equal(accepted.status, 0, accepted.output);
    assert.equal(accepted.output.trim(), '', 'TheAlgorithms/QuickSort.lean: accepted proofs must be warning-free');
  }
  console.log('Verified semantic links and sorted permutations for every random stream: QuickSort');
  {
    const accepted = runLean(readFileSync(join(examples, 'TheAlgorithms/Dijkstra.lean'), 'utf8'));
    assert.equal(accepted.status, 0, accepted.output);
    assert.equal(accepted.output.trim(), '', 'TheAlgorithms/Dijkstra.lean: accepted proofs must be warning-free');
  }
  console.log('Verified class contracts and shortest walks: PriorityQueue, dijkstra');

  // The original queue key: the loop's measure does not decrease on the graph of DIJKSTRA_BUG.md,
  // where vertex 3 is extracted twice, so the model does not return there and `dijkstra.returns`
  // is refuted.
  const unfixedDijkstra = runLean(`import JS.Verify
namespace Unfixed
verify_ts "../thealgorithms/graph/dijkstra_unfixed.ts"
def G : Array (Array (JS.Number × JS.Number)) :=
  #[#[(.ofNat 1, .ofNat 2), (.ofNat 2, .ofNat 3)], #[(.ofNat 3, .ofNat 2)], #[(.ofNat 3, .ofNat 0)], #[]]
theorem G_edges : ∀ (u : Nat) (h_u : u < G.size) (j : Nat) (h_j : j < (G[u]'h_u).size),
    (∃ v : Nat, ∃ (_ : v < G.size), ((G[u]'h_u)[j]'h_j).1 = JS.Number.ofNat v) ∧
    (∃ w : Nat, ∃ (_ : w ≤ 3), ((G[u]'h_u)[j]'h_j).2 = JS.Number.ofNat w) := by
  intro u hu j hj
  have hu' : u < 4 := hu
  rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) with rfl | rfl | rfl | rfl
  · have : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact ⟨⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩⟩
    · exact ⟨⟨2, by decide, rfl⟩, ⟨3, by decide, rfl⟩⟩
  · have : j < 1 := hj
    obtain rfl : j = 0 := by omega
    exact ⟨⟨3, by decide, rfl⟩, ⟨2, by decide, rfl⟩⟩
  · have : j < 1 := hj
    obtain rfl : j = 0 := by omega
    exact ⟨⟨3, by decide, rfl⟩, ⟨0, by decide, rfl⟩⟩
  · have : j < 0 := hj
    omega
theorem stuck : «dijkstra» G 0 = none := by
  unfold «dijkstra»; decide +kernel
ts_refute «dijkstra».returns := by
  intro h
  obtain ⟨r, hr⟩ := h G 0 (by decide) ⟨⟨by decide, by decide⟩, by decide⟩ ⟨3, by decide, G_edges⟩
  rw [stuck] at hr; cases hr
end Unfixed
`);
  // The model's obligations of the queue stay open without hand proofs; the refutation and the run are accepted.
  const dijkstraLine = readFileSync(join(here, 'graph', 'dijkstra_unfixed.ts'), 'utf8').split('\n')
    .findIndex(l => l.startsWith('export function dijkstra(')) + 1;
  const dijkstraErrors = unfixedDijkstra.output.split('\n').filter(l => l.includes('error'));
  assert.ok(dijkstraErrors.every(l => /Check\.lean:3:/.test(l) && /not proved|waits for/.test(l) &&
    !l.includes(`dijkstra_unfixed.ts:${dijkstraLine}:1:`)), dijkstraErrors.join('\n'));
  console.log('Refuted with the original queue key: dijkstra.returns on the graph [[[1, 2], [2, 3]], [[3, 2]], [[3, 0]], []]');

  // The upstream heap's loop condition: the postcondition of sinkDown is refuted at the input
  // [1, 0], which #ts_check finds, and inserting 0, 0, 1 extracts 0, 1, 0.
  const unfixed = runLean(`import JS.Verify
namespace Unfixed
verify_ts "../thealgorithms/data_structures/heap_unfixed.ts"
def ordered (a : Array JS.Number) (k : Nat) : Bool :=
  (List.range a.size).all fun i => (List.range a.size).all fun j =>
    !(k ≤ i && (j == 2 * i + 1 || j == 2 * i + 2)) || JS.Number.lessThan a[j]! a[i]! == some false
#ts_check ∀ h : MinHeap, ordered h.heap 1 → h.heap.all (!·.isNaN) → («MinHeap.sinkDown» h).all fun r => ordered r.2.heap 0
theorem sinkDown_one_zero :
    «MinHeap.sinkDown» ⟨#[JS.Number.ofNat 1, JS.Number.posZero]⟩ = some ((), ⟨#[JS.Number.ofNat 1, JS.Number.posZero]⟩) := by
  unfold «MinHeap.sinkDown»; decide +kernel
ts_refute «MinHeap.sinkDown».ensures_1 := by
  intro h
  have := h ⟨#[JS.Number.ofNat 1, JS.Number.posZero]⟩ (by decide) (fun i ⟨h1, _⟩ => by simp at h1; omega)
    (fun i ⟨h1, _⟩ => by simp at h1; omega)
    (fun i hi => by simp at hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp)
    _ sinkDown_one_zero 0 (by decide)
  revert this; decide +kernel
theorem extracts :
    («MinHeap.constructor».bind fun h => («MinHeap.insert» h JS.Number.posZero).bind fun r =>
      («MinHeap.insert» r.2 JS.Number.posZero).bind fun r => («MinHeap.insert» r.2 (JS.Number.ofNat 1)).bind fun r =>
      («MinHeap.extract» r.2).bind fun e1 => («MinHeap.extract» e1.2).bind fun e2 => («MinHeap.extract» e2.2).map fun e3 =>
      [e1.1, e2.1, e3.1]) = some [JS.Number.posZero, JS.Number.ofNat 1, JS.Number.posZero] := by
  unfold «MinHeap.constructor» «MinHeap.insert» «MinHeap.extract»; decide +kernel
end Unfixed
`);
  assert.ok(unfixed.output.includes('Counterexample (test 7/512):\nh = {heap: [1, 0]}'), unfixed.output);
  const errors = unfixed.output.split('\n').filter(l => l.includes('error'));
  assert.ok(errors.every(l => /not proved|waits for/.test(l) && !l.includes('sinkDown».ensures_1')), errors.join('\n'));
  assert.ok(!unfixed.output.includes('Check.lean:9:'), 'the refutation and the runs are accepted');
  console.log('Refuted with the upstream loop condition: MinHeap.sinkDown.ensures_1 at h = {heap: [1, 0]}; [0, 0, 1] extracts [0, 1, 0]');
  for (const [file, diagnostic] of blocked) {
    const path = resolve(here, 'blocked', file);
    const result = runLean(`import JS.Verify\nverify_ts ${JSON.stringify(path)}\n`);
    assert.notEqual(result.status, 0, `${file}: unexpectedly accepted`);
    assert.ok(result.output.includes(diagnostic), `${file}: unexpected diagnostic:\n${result.output}`);
    console.log(`Blocked ${file}: ${diagnostic}`);
  }

  const load = async text => {
    const { outputText, diagnostics } = ts.transpileModule(text, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
      reportDiagnostics: true,
    });
    assert.equal(diagnostics.length, 0);
    return import(`data:text/javascript;base64,${Buffer.from(outputText).toString('base64')}`);
  };
  const original = file => execFileSync('git', ['-C', upstream, 'show', `${commit}:${file}`], { encoding: 'utf8' });
  const originalSearch = (await load(original('search/linear_search.ts'))).linearSearch;
  const originalSort = (await load(original('sorts/merge_sort.ts'))).mergeSort;
  const patchedSearch = (await load(readFileSync(join(here, 'linear_search.ts'), 'utf8'))).linearSearch;
  const patchedSort = (await load(readFileSync(join(here, 'merge_sort.ts'), 'utf8'))).mergeSort;
  const sortCases = [];
  for (const [file, name] of [['bubble_sort.ts', 'bubbleSort'], ['insertion_sort.ts', 'insertionSort'], ['selection_sort.ts', 'selectionSort']]) {
    sortCases.push([name, (await load(original(`sorts/${file}`)))[name],
      (await load(readFileSync(join(here, 'shallow', file), 'utf8')))[name]]);
  }
  const upstreamBinary = (await load(original('search/binary_search.ts'))).binarySearchIterative;
  const localBinary = (await load(readFileSync(join(here, 'shallow/binary_search.ts'), 'utf8'))).binarySearchIterative;
  const upstreamQuickSort = (await load(original('sorts/quick_sort.ts'))).QuickSort;
  const localQuickSort = (await load(readFileSync(join(here, 'quick_sort.ts'), 'utf8'))).QuickSort;
  const randomStreams = [[0], [0.5], [1 - Number.EPSILON / 2], [0, 0.25, 0.75, 1 - Number.EPSILON / 2]];
  function randomSort(sort, xs, stream) {
    const random = Math.random;
    let cursor = 0;
    Math.random = () => stream[cursor++ % stream.length];
    try {
      const input = xs.slice();
      const result = sort(input, 0, input.length - 1);
      assert.equal(result, input, 'QuickSort: in-place return');
      return { result, cursor };
    } finally {
      Math.random = random;
    }
  }
  const values = [-Infinity, -1, -0, 0, 1, Infinity, NaN];
  let arrays = 0;
  function checkArray(xs) {
    arrays++;
    for (const stream of randomStreams) {
      const actual = randomSort(localQuickSort, xs, stream);
      assert.deepEqual(actual, randomSort(upstreamQuickSort, xs, stream),
        `QuickSort: source fidelity and oracle consumption for ${JSON.stringify(stream)}`);
      for (const value of values) {
        assert.equal(actual.result.filter(x => Object.is(x, value)).length,
          xs.filter(x => Object.is(x, value)).length, 'QuickSort: bitwise permutation');
      }
      if (!xs.some(Number.isNaN)) {
        assert.ok(actual.result.every((value, index) => index === 0 || actual.result[index - 1] <= value),
          'QuickSort: sorted result');
      }
    }
    for (const target of values) assert.equal(patchedSearch(xs, target), originalSearch(xs, target));
    for (const [name, upstreamSort, localSort] of sortCases) {
      const expected = upstreamSort(xs.slice());
      const input = xs.slice();
      const actual = localSort(input);
      assert.equal(actual, input, `${name}: in-place return`);
      assert.deepEqual(actual, expected, `${name}: source fidelity`);
    }
    if (!xs.some(Number.isNaN)) {
      const sorted = xs.slice().sort((a, b) => a - b);
      for (const target of values.filter(x => !Number.isNaN(x))) {
        assert.equal(localBinary(sorted, target, 0, sorted.length - 1), upstreamBinary(sorted, target));
      }
    }
    const before = xs.slice();
    const expected = originalSort(xs);
    const actual = patchedSort(xs);
    assert.equal(actual.length, expected.length);
    assert.ok(actual.every((value, index) => Object.is(value, expected[index])), `merge mismatch for ${xs}`);
    assert.deepEqual(xs, before, 'merge sort must preserve its input');
    assert.notEqual(actual, xs, 'merge sort must return a fresh array, including empty and singleton inputs');
    if (!xs.some(Number.isNaN)) {
      assert.ok(actual.every((value, index) => index === 0 || actual[index - 1] <= value));
    }
  }
  function enumerate(xs, remaining) {
    checkArray(xs);
    if (remaining === 0) return;
    for (const value of values) enumerate([...xs, value], remaining - 1);
  }
  enumerate([], 4);
  console.log(`Differential checks against ${commit}: ${arrays} arrays, ${arrays * values.length} searches, ${arrays} merge sorts and ${arrays * sortCases.length} in-place sorts; iterative binary search on the NaN-free inputs`);
  console.log(`QuickSort differential checks: ${arrays * randomStreams.length} runs with matching random samples and consumption`);

  // The mean, with its reducer callback: the same value, or the same error for an empty array.
  const originalMean = (await load(original('maths/calculate_mean.ts'))).calculateMean;
  const patchedMean = (await load(readFileSync(join(here, 'calculate_mean.ts'), 'utf8'))).calculateMean;
  const outcome = (f, xs) => { try { return ['ok', f(xs)]; } catch (e) { return ['throw', e.message]; } };
  let means = 0;
  (function means_(xs, remaining) {
    const [a, b] = [outcome(patchedMean, xs), outcome(originalMean, xs)];
    assert.ok(a[0] === b[0] && Object.is(a[1], b[1]), `calculateMean mismatch for ${xs}`);
    means++;
    if (remaining > 0) for (const value of values) means_([...xs, value], remaining - 1);
  })([], 4);
  console.log(`calculateMean: ${means} differential checks against ${commit}`);

  // The data structures: every sequence of up to five operations, with the outcome of each
  // (its result or the thrown error's message) compared with the original class's.
  const run = (make, ops, steps) => {
    const o = make();
    return steps.map(([op, arg]) => { try { return ['ok', ops[op](o, arg)]; } catch (e) { return ['throw', e.message]; } });
  };
  const same = (a, b) => a.length === b.length && a.every((x, i) => x[0] === b[i][0] && Object.is(x[1], b[i][1]));
  function sequences(names, args, n, visit, prefix = []) {
    visit(prefix);
    if (n === 0) return;
    for (const op of names) for (const a of args[op]) sequences(names, args, n - 1, visit, [...prefix, [op, a]]);
  }
  const heapValues = [-1, -0, 0, 1, 2];
  const originalHeap = (await load(original('data_structures/heap/heap.ts'))).MinHeap;
  const fixedHeap = (await load(readFileSync(join(here, 'data_structures', 'heap.ts'), 'utf8'))).MinHeap;
  const unfixedHeap = (await load(readFileSync(join(here, 'data_structures', 'heap_unfixed.ts'), 'utf8'))).MinHeap;
  const heapOps = { insert: (h, x) => h.insert(x), extract: h => h.extract(), size: h => h.size(), isEmpty: h => h.isEmpty() };
  // Whether every extraction returns a smallest element present, as the contracts state.
  const extractsMinima = (steps, outcomes) => {
    const present = [];
    return steps.every(([op, x], i) => {
      if (op === 'insert') { present.push(x); return true; }
      if (op !== 'extract' || !present.length) return true;
      const r = outcomes[i][1];
      const k = present.findIndex(y => Object.is(y, r));
      if (k < 0 || present.some(y => !(r <= y))) return false;
      present.splice(k, 1);
      return true;
    });
  };
  let heapRuns = 0, heapBugs = 0;
  sequences(Object.keys(heapOps), { insert: heapValues, extract: [0], size: [0], isEmpty: [0] }, 5, steps => {
    heapRuns++;
    const expected = run(() => new originalHeap(), heapOps, steps);
    assert.ok(same(run(() => new unfixedHeap(), heapOps, steps), expected), `MinHeap mismatch for ${JSON.stringify(steps)}`);
    const fixed = run(() => new fixedHeap(), heapOps, steps);
    assert.ok(extractsMinima(steps, fixed), `the fixed MinHeap extracts a non-minimum for ${JSON.stringify(steps)}`);
    // The fix may return the other one of two equal minima, `0` and `-0`.
    const equal = fixed.every((x, i) => x[0] === expected[i][0] && x[1] === expected[i][1]);
    if (!equal) {
      heapBugs++;
      assert.ok(!extractsMinima(steps, expected), `the fix changes a correct run ${JSON.stringify(steps)}`);
    }
  });
  const bug = [['insert', 0], ['insert', 0], ['insert', 1], ['extract', 0], ['extract', 0], ['extract', 0]];
  assert.deepEqual(run(() => new originalHeap(), heapOps, bug).slice(3).map(x => x[1]), [0, 1, 0]);
  assert.deepEqual(run(() => new fixedHeap(), heapOps, bug).slice(3).map(x => x[1]), [0, 0, 1]);
  const originalStack = (await load(original('data_structures/stack/stack.ts'))).Stack;
  const patchedStack = (await load(readFileSync(join(here, 'data_structures', 'stack.ts'), 'utf8'))).Stack;
  const stackOps = { push: (s, x) => s.push(x), pop: s => s.pop(), top: s => s.top(), length: s => s.length(), isEmpty: s => s.isEmpty() };
  let stackRuns = 0;
  for (const limit of [undefined, 0, 2]) {
    sequences(Object.keys(stackOps), { push: [-0, 1], pop: [0], top: [0], length: [0], isEmpty: [0] }, 5, steps => {
      stackRuns++;
      assert.ok(same(run(() => new patchedStack(limit ?? Number.MAX_VALUE), stackOps, steps), run(() => new originalStack(limit), stackOps, steps)),
        `Stack mismatch for ${limit} ${JSON.stringify(steps)}`);
    });
  }
  const originalQueue = (await load(original('data_structures/queue/array_queue.ts'))).ArrayQueue;
  const patchedQueue = (await load(readFileSync(join(here, 'data_structures', 'array_queue.ts'), 'utf8'))).ArrayQueue;
  const queueOps = { enqueue: (q, x) => q.enqueue(x), dequeue: q => q.dequeue(), peek: q => q.peek(), length: q => q.length(), isEmpty: q => q.isEmpty() };
  let queueRuns = 0;
  sequences(Object.keys(queueOps), { enqueue: [-0, 1], dequeue: [0], peek: [0], length: [0], isEmpty: [0] }, 5, steps => {
    queueRuns++;
    assert.ok(same(run(() => new patchedQueue(), queueOps, steps), run(() => new originalQueue(), queueOps, steps)), `ArrayQueue mismatch for ${JSON.stringify(steps)}`);
  });
  // Knapsack: every capacity up to 6 and weights in 1..3 with values in -1..3 for up to four items,
  // compared with the original, with the spec function `best` and with the best selection; arrays of
  // different lengths throw the original's error.
  const originalKnapsack = (await load(original('dynamic_programming/knapsack.ts'))).knapsack;
  const patchedKnapsack = (await load(readFileSync(join(here, 'dynamic_programming', 'knapsack.ts'), 'utf8'))).knapsack;
  const best = (await load(readFileSync(join(here, 'dynamic_programming', 'knapsack_spec.ts'), 'utf8'))).best;
  let knapsackRuns = 0;
  const items = (n, xs) => n === 0 ? [[]] : items(n - 1, xs).flatMap(r => xs.map(x => [...r, x]));
  for (let n = 0; n <= 4; n++) {
    for (const weights of items(n, [1, 2, 3])) {
      for (const values of [...items(n, [-1, 0, 3]), ...items(n === 0 ? 0 : n - 1, [2])]) {
        for (let capacity = 0; capacity <= 6; capacity++) {
          knapsackRuns++;
          const expected = outcome(() => originalKnapsack(capacity, weights.slice(), values.slice()));
          const actual = outcome(() => patchedKnapsack(capacity, weights, values));
          assert.ok(same([actual], [expected]), `knapsack mismatch for ${capacity} ${weights} ${values}`);
          if (weights.length !== values.length) {
            assert.equal(actual[0], 'throw');
            continue;
          }
          assert.ok(Object.is(actual[1], best(capacity, weights, values, n)), `knapsack differs from best for ${capacity} ${weights} ${values}`);
          let max = -Infinity;
          for (let sel = 0; sel < 1 << n; sel++) {
            let w = 0, v = 0;
            for (let i = 0; i < n; i++) if (sel & (1 << i)) { w += weights[i]; v += values[i]; }
            if (w <= capacity) max = Math.max(max, v);
          }
          assert.equal(actual[1], max, `knapsack is not optimal for ${capacity} ${weights} ${values}`);
        }
      }
    }
  }
  console.log(`Differential checks of knapsack: ${knapsackRuns} runs against the original, the recurrence and the best selection`);
  // Bellman-Ford: random graphs of up to five vertices with multiple edges, self-loops and integer
  // weights in -3..5, from every start, compared with the original and with brute force: a negative
  // cycle reachable from the start exactly when the result is undefined, and otherwise the least
  // cost of a walk of fewer than n edges to each vertex, which is the least cost of any walk.
  const originalBellmanFord = (await load(original('graph/bellman_ford.ts'))).bellmanFord;
  const patchedBellmanFord = (await load(readFileSync(join(here, 'graph', 'bellman_ford.ts'), 'utf8'))).bellmanFord;
  let seed = 0x9e3779b9;
  const random = n => { seed = (Math.imul(seed ^ (seed >>> 15), 0x2c1b3c6d) + 0x6d2b79f5) >>> 0; return seed % n; };
  let bellmanFordRuns = 0, negativeCycles = 0;
  for (let t = 0; t < 4000; t++) {
    const n = 1 + random(5);
    const graph = Array.from({ length: n }, () => Array.from({ length: random(4) }, () => [random(n), random(9) - 3]));
    // The vertices reachable from each vertex, and whether a simple cycle through it costs less than zero.
    const reach = u => { const seen = new Set([u]); const todo = [u]; while (todo.length) for (const [v] of graph[todo.pop()]) if (!seen.has(v)) { seen.add(v); todo.push(v); } return seen; };
    const negativeAt = x => {
      const walk = (u, cost, visited) => graph[u].some(([v, w]) => (v === x && cost + w < 0) || (!visited.has(v) && walk(v, cost + w, new Set([...visited, v]))));
      return walk(x, 0, new Set([x]));
    };
    for (let start = 0; start < n; start++) {
      bellmanFordRuns++;
      const expected = originalBellmanFord(graph, start);
      const actual = patchedBellmanFord(graph, start);
      assert.ok(expected === undefined ? actual === undefined : actual !== undefined && actual.length === expected.length && actual.every((d, i) => Object.is(d, expected[i])), `bellmanFord mismatch for ${JSON.stringify(graph)} ${start}`);
      const negative = [...reach(start)].some(negativeAt);
      assert.equal(actual === undefined, negative, `bellmanFord negative cycle for ${JSON.stringify(graph)} ${start}`);
      if (negative) { negativeCycles++; continue; }
      const best = Array(n).fill(Infinity);
      const walks = (u, cost, edges) => { best[u] = Math.min(best[u], cost); if (edges < n - 1) for (const [v, w] of graph[u]) walks(v, cost + w, edges + 1); };
      walks(start, 0, 0);
      assert.deepEqual(actual, best, `bellmanFord distances for ${JSON.stringify(graph)} ${start}`);
    }
  }
  console.log(`Differential checks of bellmanFord: ${bellmanFordRuns} runs against the original and brute force, ${negativeCycles} with a reachable negative cycle`);
  // Dijkstra: random graphs of up to six vertices with multiple edges, self-loops and weights in
  // 0..5, from every start. The original, its local copy and the fixed version return the least
  // costs of walks, found by brute force; the local copy extracts the original's vertices in the
  // same order; the fixed version extracts every vertex at most once. The original extracts a
  // vertex twice on the reproduction graph of DIJKSTRA_BUG.md, and 2^(k + 2) - 3 times on its
  // family of 3k + 1 vertices.
  const tracing = module => {
    const log = [];
    const extract = module.PriorityQueue.prototype.extract;
    module.PriorityQueue.prototype.extract = function () { const entry = extract.call(this); log.push(entry[0]); return entry; };
    return (graph, start) => { log.length = 0; const result = module.dijkstra(graph, start); return [result, log.slice()]; };
  };
  const originalDijkstra = tracing(await load(original('data_structures/heap/heap.ts') + '\n' +
    original('graph/dijkstra.ts').replace(/^import .*$/m, '')));
  const unfixedDijkstraRun = tracing(await load(readFileSync(join(here, 'graph', 'dijkstra_unfixed.ts'), 'utf8')));
  const fixedDijkstra = tracing(await load(readFileSync(join(here, 'graph', 'dijkstra.ts'), 'utf8')));
  let dijkstraRuns = 0, reextractions = 0;
  for (let t = 0; t < 4000; t++) {
    const n = 1 + random(6);
    const graph = Array.from({ length: n }, () => Array.from({ length: random(4) }, () => [random(n), random(6)]));
    for (let start = 0; start < n; start++) {
      dijkstraRuns++;
      const best = Array(n).fill(Infinity);
      const walks = (u, cost, edges) => { best[u] = Math.min(best[u], cost); if (edges < n - 1) for (const [v, w] of graph[u]) walks(v, cost + w, edges + 1); };
      walks(start, 0, 0);
      const [expected, expectedLog] = originalDijkstra(graph, start);
      const [copy, copyLog] = unfixedDijkstraRun(graph, start);
      const [fixed, fixedLog] = fixedDijkstra(graph, start);
      assert.deepEqual(expected, best, `original dijkstra distances for ${JSON.stringify(graph)} ${start}`);
      assert.deepEqual(copy, expected, `dijkstra_unfixed mismatch for ${JSON.stringify(graph)} ${start}`);
      assert.deepEqual(copyLog, expectedLog, `dijkstra_unfixed extraction order for ${JSON.stringify(graph)} ${start}`);
      assert.deepEqual(fixed, best, `fixed dijkstra distances for ${JSON.stringify(graph)} ${start}`);
      assert.equal(new Set(fixedLog).size, fixedLog.length, `fixed dijkstra extracts a vertex twice for ${JSON.stringify(graph)} ${start}`);
      if (new Set(expectedLog).size < expectedLog.length) reextractions++;
    }
  }
  const reproduction = [[[1, 2], [2, 3]], [[3, 2]], [[3, 0]], []];
  assert.deepEqual(originalDijkstra(reproduction, 0), [[0, 2, 3, 3], [0, 1, 3, 2, 3]]);
  assert.deepEqual(fixedDijkstra(reproduction, 0), [[0, 2, 3, 3], [0, 1, 2, 3]]);
  const family = k => {
    const graph = [[]];
    let x = 0;
    for (let i = 1; i <= k; i++) {
      const s = 2 ** (k - i), p = graph.length, q = p + 1, y = p + 2;
      graph.push([], [], []);
      graph[x].push([p, 2 * s], [q, 3 * s]);
      graph[p].push([y, 2 * s]);
      graph[q].push([y, 0]);
      x = y;
    }
    return graph;
  };
  for (const k of [1, 5, 10]) {
    assert.equal(originalDijkstra(family(k), 0)[1].length, 2 ** (k + 2) - 3, `original dijkstra extractions on the family for ${k}`);
    assert.equal(fixedDijkstra(family(k), 0)[1].length, 3 * k + 1, `fixed dijkstra extractions on the family for ${k}`);
  }
  console.log(`Differential checks of dijkstra: ${dijkstraRuns} runs against the original, its local copy and brute force; the original extracts a vertex twice in ${reextractions} of them, and 2^(k + 2) - 3 times on the family of DIJKSTRA_BUG.md`);
  console.log(`Differential checks of the data structures: ${heapRuns} MinHeap runs (the fix changes ${heapBugs}), ${stackRuns} Stack runs, ${queueRuns} ArrayQueue runs`);
} finally {
  rmSync(temporary, { recursive: true, force: true });
}
