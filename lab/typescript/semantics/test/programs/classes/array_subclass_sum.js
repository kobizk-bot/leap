class Values extends Array { sum() { return this.reduce((total, value) => total + value, 0); } }
export function main() { const values = new Values(); values.push(1, 2, 3); return [values.sum(), values.join('-')]; }
