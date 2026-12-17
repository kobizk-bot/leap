export async function main() { return await new Promise(r => setTimeout(function (a, b) { r([a, b, typeof this]); }, 1, "x", "y")); }
