// Host ABI v2 constants. Each value mirrors crates/beamc-wasm-abi/src/lib.rs, and
// crates/beamc-wasm-abi/tests/js_constants.rs fails if the two disagree.

/** The reactor host ABI this package drives (`beamrt_wasm_abi_version`). */
export const HOST_ABI_VERSION = 2;

export const HOST_OK = 0;
export const HOST_ERROR = -1;
export const HOST_REENTRANT = -2;
/** `beamrt_wasm_step` result for a rejected call: all 64 bits set. */
export const STEP_ERROR = -1n;

export const MORE_WORK = 0;
export const WAIT_TIMER = 1;
export const IDLE = 2;
export const EXITED = 3;

/** The runtime asks `random_bytes` for at most this many bytes per call. */
export const RANDOM_CHUNK = 65536;

/** Reasons exchanged by `port_open` and `beamrt_wasm_port_exit` (`beamc_wasm_abi::HostReason`). */
export const HOST_REASONS = Object.freeze({
  normal: 0,
  eio: 1,
  enoent: 2,
  eacces: 3,
  enotsup: 4,
  enomem: 5,
  emfile: 6,
  econnrefused: 7,
  econnreset: 8,
  etimedout: 9,
  epipe: 10,
} as const);

export type PortReason = keyof typeof HOST_REASONS;

/** A tagged BEAM term of one reactor instance, such as a port or a pid. */
export type Term = bigint & { readonly __beamTerm: unique symbol };

export function isPortReason(value: unknown): value is PortReason {
  return typeof value === 'string' && Object.prototype.hasOwnProperty.call(HOST_REASONS, value);
}
