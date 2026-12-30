// Package-internal state shared by the core and the protocol helpers. Not exported.

export interface Limits {
  readonly maxFrameBytes: number;
  readonly window: number;
}

const DEFAULT_LIMITS: Limits = Object.freeze({ maxFrameBytes: 64 * 1024, window: 256 * 1024 });
const limits = new WeakMap<object, Limits>();

export function registerLimits(port: object, value: Limits): void {
  limits.set(port, value);
}

/** The reactor limits behind a port handle, or the defaults for a handle made elsewhere. */
export function limitsOf(port: object): Limits {
  return limits.get(port) ?? DEFAULT_LIMITS;
}
