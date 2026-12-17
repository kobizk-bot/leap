// expect: 3:9: 'new Error' takes only a message in typed code
export function fail(cause: unknown): never {
  throw new Error('failed', { cause });
}
