// Host ABI constants. Each value mirrors crates/beamc-wasm-abi/src/lib.rs, and
// crates/beamc-wasm-abi/tests/js_constants.rs fails if the two disagree.

/** The reactor host ABI this package drives (`beamrt_wasm_abi_version`). */
export const HOST_ABI_VERSION = 3;

export const HOST_OK = 0;
export const HOST_ERROR = -1;
export const HOST_REENTRANT = -2;
/**
 * `port_command`: this step is full, and not one byte of the frame was taken; the runtime
 * holds the frame and its sender, and offers it again in a later step. A runtime up to .15
 * takes it as any failure (eio), as before. Never the answer to a step's first frame.
 */
export const HOST_BUSY = 1;
/** `beamrt_wasm_step` result for a rejected call: all 64 bits set. */
export const STEP_ERROR = -1n;

export const MORE_WORK = 0;
export const WAIT_TIMER = 1;
export const IDLE = 2;
export const EXITED = 3;

/**
 * The optional `beamrt_wasm_fatal() -> u32` export (`SYM_FATAL`): after a trap, the address
 * of the runtime's `FatalBlock`, four little-endian u32 fields written before trapping. These
 * mirror `beamc-wasm-abi` (`FATAL_*`, `FatalBlock`); tests/js_constants.rs keeps them equal.
 */
export const SYM_FATAL = 'beamrt_wasm_fatal';
export const FATAL_MAGIC = 0xbea7fa7a;
/** `FatalBlock.kind`: the runtime could not allocate `requested` bytes (memory: `memory`). */
export const FATAL_OUT_OF_MEMORY = 1;
/** `FatalBlock.kind`: a runtime invariant failed or the runtime panicked (a bug in the runtime). */
export const FATAL_INTERNAL_ERROR = 2;
export const FATAL_BLOCK_BYTES = 16;
export const FATAL_FIELDS = Object.freeze({ magic: 0, kind: 4, requested: 8, memory: 12 } as const);

/**
 * The runtime's `inet` driver. This package gives the guest no sockets of its own: every one of
 * them answers `EPROTONOSUPPORT` (the WASI errno), so `gen_tcp` and `gen_udp` return
 * `{error, eprotonosupport}`. Programs reach the network through host ports.
 */
export const HOST_SOCKETS = Object.freeze([
  'socket_lookup', 'socket_open', 'socket_bind', 'socket_listen', 'socket_accept', 'socket_connect',
  'socket_connect_result', 'socket_name', 'socket_send', 'socket_recv', 'socket_shutdown',
  'socket_watch', 'socket_close',
] as const);
export const EPROTONOSUPPORT = 66;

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

/**
 * Why a port ended, carried by its `signal.reason` as `portEnd`: the guest closed it (or its
 * owner ended), the VM ended (exit, trap or disposal), or the host exited it with `reason`.
 */
export type PortEnd = { readonly by: 'guest' } | { readonly by: 'vm' } | { readonly by: 'host'; readonly reason: PortReason };

/** The PortEnd of a port's `signal.reason`, or undefined for any other value. */
export function portEndOf(reason: unknown): PortEnd | undefined {
  return (reason as { portEnd?: PortEnd } | null | undefined)?.portEnd;
}
