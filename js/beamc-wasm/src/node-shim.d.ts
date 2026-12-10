// The package's only dependency is TypeScript, so declare the Node API it uses.
declare module 'node:fs/promises' {
  export function readFile(path: string | URL): Promise<Uint8Array<ArrayBuffer>>;
}
declare module 'node:dns' {
  export function lookup(hostname: string, options: object,
    callback: (error: Error | null, address: string | { address: string; family: number }[], family?: number) => void): void;
}
// The socket node:net and node:tls share (global: a type in a .d.ts imports nothing).
interface NodeSocket {
  readonly remoteAddress?: string;
  readonly readableLength?: number;
  readonly remotePort?: number;
  pause(): this;
  resume(): this;
  write(chunk: Uint8Array, callback?: (error?: Error | null) => void): boolean;
  end(callback?: () => void): this;
  destroy(error?: Error): this;
  on(event: string, listener: (...args: any[]) => void): this;
  once(event: string, listener: (...args: any[]) => void): this;
  removeAllListeners(event: string): this;
}
declare module 'node:net' {
  export function isIP(input: string): number;
  export interface Socket extends NodeSocket {}
  export function connect(options: object): Socket;
}
declare module 'node:tls' {
  export interface TLSSocket extends NodeSocket {
    readonly alpnProtocol: string | false | null;
  }
  export type ConnectionOptions = { [key: string]: unknown };
  export function connect(options: ConnectionOptions): TLSSocket;
}
