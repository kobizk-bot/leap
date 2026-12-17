export function main() { let id; const state = {}; ({id, ...state.extra} = {id: 1, name: 'Ada', active: true}); return [id, state.extra]; }
