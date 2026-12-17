class Example { static constructor() { return 'static'; } constructor() { this.value = 'instance'; } }
export function main() { return [Example.constructor(), new Example().value, Example.prototype.constructor === Example, Example.hasOwnProperty('constructor')]; }
