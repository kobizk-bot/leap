export function main() { return Promise.reject(4).then(x => "no").catch(e => "caught " + e); }
