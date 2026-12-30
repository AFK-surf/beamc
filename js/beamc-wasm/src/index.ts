// @beamc/wasm core. Zero dependencies and no platform imports: every global it uses is
// Web-standard, so this entry loads unchanged on the Web, Node, Bun and Workers.

export {
  HOST_ABI_VERSION, HOST_REASONS, isPortReason, portEndOf, type PortEnd, type PortReason, type Term,
} from './abi.js';
export {
  compileWasm, defaultAdapter, standardAdapter,
  TIME_SLICE, WORKERS_SLICE,
  type AdapterOptions, type RuntimeAdapter, type Slice, type WasmSource,
} from './adapter.js';
export {
  createReactor, DEFAULT_MAX_FRAME_BYTES, DEFAULT_WINDOW,
  stdioLines,
  type HostDriver, type PortHandle, type Reactor, type ReactorOptions, type ReactorState, GuestOutOfMemory, RuntimeInternalError,
} from './reactor.js';
