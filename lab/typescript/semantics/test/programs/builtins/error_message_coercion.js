export function main() {
  return new Error({toString(){return "message";}}).message;
}
