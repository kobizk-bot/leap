export * from './one.ts';
// @ts-ignore: both modules export 'x', which makes the name ambiguous
export * from './two.ts';
