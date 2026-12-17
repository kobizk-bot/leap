export function main() {
  let count=0;const result=[1,2,3].some(v=>{count++;return v===2;});return [result,count];
}
