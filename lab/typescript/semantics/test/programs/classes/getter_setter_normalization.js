class User { stored = ''; get name() { return this.stored; } set name(value) { this.stored = value.trim().toUpperCase(); } }
export function main() { const user = new User(); user.name = '  Ada  '; return user.name; }
