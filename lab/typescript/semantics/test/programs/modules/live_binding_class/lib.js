export let C = class { get kind() { return 'old'; } };
export function replace() { C = class { get kind() { return 'new'; } }; }
