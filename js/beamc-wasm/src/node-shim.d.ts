// The package's only dependency is TypeScript, so declare the Node API it uses.
declare module 'node:fs/promises' {
  export function readFile(path: string | URL): Promise<Uint8Array<ArrayBuffer>>;
}
