export function main() {
  const cause={x:1};const e=new Error("m",{cause});return [e.cause===cause,e.message,Object.keys(e),e instanceof Error];
}
