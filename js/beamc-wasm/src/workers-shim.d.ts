// The package's only dependency is TypeScript, so declare the Workers API it uses.
declare module 'cloudflare:workers' {
  export interface DurableObjectState {
    abort(reason?: string): void;
  }
  export abstract class DurableObject<Env = unknown> {
    protected ctx: DurableObjectState;
    protected env: Env;
    constructor(ctx: DurableObjectState, env: Env);
    fetch?(request: Request): Response | Promise<Response>;
    alarm?(): void | Promise<void>;
  }
}
declare module 'cloudflare:sockets' {
  export function connect(address: { hostname: string; port: number },
    options?: { secureTransport?: 'off' | 'on' | 'starttls'; allowHalfOpen?: boolean }): unknown;
}
