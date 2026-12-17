import './a.js';
console.log('b throws');
throw new TypeError('in cycle');
