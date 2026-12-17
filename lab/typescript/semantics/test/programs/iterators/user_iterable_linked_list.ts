class Node<T> {
  value: T;
  next: Node<T> | null;
  constructor(value: T, next: Node<T> | null) { this.value = value; this.next = next; }
}
class List<T> implements Iterable<T> {
  head: Node<T> | null = null;
  push(v: T): this { this.head = new Node(v, this.head); return this; }
  [Symbol.iterator](): Iterator<T> {
    let cur = this.head;
    return {
      next(): IteratorResult<T> {
        if (cur === null) return { value: undefined, done: true };
        const value = cur.value;
        cur = cur.next;
        return { value, done: false };
      },
    };
  }
}
export function main() {
  const l = new List<string>().push("c").push("b").push("a");
  const out: string[] = [];
  for (const s of l) out.push(s);
  return [out.join(""), new Set(l).size, new Map([...l].map((s, i): [string, number] => [s, i])).get("b")];
}
