export let total = 0;
export function makeCounter() { let own = 0; return () => { own++; total++; return own; }; }
