export function main() {
  const a=[2];return a.map(function(v,i,o){return [v,i,o===a,this===undefined];});
}
