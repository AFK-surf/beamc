// One host call per port. The guest side is erlang/src/beamc_wasm_rpc.erl.
//
// guest -> host  01 CALL   <<1, RecvWin:32, Method:str, Args/binary>>
//                0F CREDIT <<16#0F, Bytes:32>>
// host -> guest  81 REPLY  <<16#81, Result/binary>>          (terminal)
//                82 CHUNK  <<16#82, Data/binary>> * then 83 END <<16#83>> (terminal)
//                FF ERROR  <<255, Reason:str, Message:str>>  (terminal)
//
// A reply that fits the initial window and one frame is a REPLY. Anything larger, and every
// ReadableStream result, is streamed as CHUNK frames within the guest's credit. After the
// terminal frame the host ends the port with port_exit(normal). When the guest closes the
// port (a timeout, or the owner's exit), the method's signal aborts.

import { FrameReader, FrameWriter, OP_CREDIT_TO_HOST, failPort, finishPort, pumpToGuest } from './protocol.js';
import { limitsOf } from './internal.js';
import type { HostDriver, PortHandle } from './reactor.js';

export const RPC_CALL = 0x01;
export const RPC_REPLY = 0x81;
export const RPC_CHUNK = 0x82;
export const RPC_END = 0x83;

export type RpcMethod<Env> = (
  args: Uint8Array,
  ctx: { env: Env; signal: AbortSignal },
) => Promise<Uint8Array | ReadableStream<Uint8Array>>;

export interface RpcSpec<Env> {
  names: readonly string[];
  methods: Record<string, RpcMethod<Env>>;
}

interface CallState {
  called: boolean;
  credit: number;
  grant: ((bytes: number) => void) | undefined;
}

/**
 * Builds the reason string of an ERROR frame from a rejected method: an error's string
 * `reason` property if it has one, otherwise `error`.
 */
function reasonOf(error: unknown): string {
  const reason = (error as { reason?: unknown } | null)?.reason;
  return typeof reason === 'string' && reason.length > 0 ? reason : 'error';
}

function messageOf(error: unknown): string {
  return error instanceof Error ? error.message : String(error);
}

const singleChunk = (bytes: Uint8Array) =>
  new ReadableStream<Uint8Array>({
    start(controller) {
      controller.enqueue(bytes);
      controller.close();
    },
  });

export function rpcDriver<Env>(spec: RpcSpec<Env>): HostDriver<Env> {
  const methods = spec.methods;
  const calls = new WeakMap<PortHandle<Env>, CallState>();

  const fail = (port: PortHandle<Env>, reason: string, message: string) => {
    failPort(port, reason, message);
  };

  async function run(port: PortHandle<Env>, state: CallState, window: number, method: RpcMethod<Env>, args: Uint8Array) {
    let result: Uint8Array | ReadableStream<Uint8Array>;
    try {
      result = await method(args, { env: port.env, signal: port.signal });
    } catch (error) {
      if (port.isOpen) fail(port, reasonOf(error), messageOf(error));
      return;
    }
    if (!port.isOpen) {
      if (result instanceof ReadableStream) result.cancel(port.signal.reason).catch(() => undefined);
      return;
    }
    if (result instanceof Uint8Array) {
      if (result.length <= window && result.length + 1 <= limitsOf(port).maxFrameBytes) {
        finishPort(port, new FrameWriter().u8(RPC_REPLY).rest(result).finish());
        return;
      }
      result = singleChunk(result);
    }
    if (!(result instanceof ReadableStream)) {
      fail(port, 'badarg', 'an rpc method must resolve to a Uint8Array or a ReadableStream');
      return;
    }
    const pump = pumpToGuest(
      port,
      result,
      chunk => new FrameWriter().u8(RPC_CHUNK).rest(chunk).finish(),
      () => Uint8Array.of(RPC_END),
    );
    state.grant = pump.grant;
    pump.grant(state.credit);
    state.credit = 0;
    let outcome: 'ended' | 'closed';
    try {
      outcome = await pump.done;
    } catch (error) {
      if (port.isOpen) fail(port, reasonOf(error), messageOf(error));
      return;
    }
    if (outcome === 'ended') port.exit('normal');
  }

  return {
    names: spec.names,
    open(port) {
      calls.set(port, { called: false, credit: 0, grant: undefined });
    },
    command(port, payload) {
      const state = calls.get(port)!;
      const frame = new FrameReader(payload);
      const op = frame.u8();
      if (op === OP_CREDIT_TO_HOST) {
        const bytes = frame.u32();
        if (state.grant) state.grant(bytes);
        else state.credit += bytes;
        return;
      }
      if (op !== RPC_CALL || state.called) throw new Error(`unexpected rpc frame ${op}`);
      state.called = true;
      const window = frame.u32();
      const name = frame.str();
      const args = frame.rest();
      state.credit += window;
      const method = Object.prototype.hasOwnProperty.call(methods, name) ? methods[name] : undefined;
      if (typeof method !== 'function') {
        fail(port, 'undef', `no rpc method ${name} on ${port.name}`);
        return;
      }
      void run(port, state, window, method, args);
    },
    closed(port) {
      calls.delete(port);
    },
  };
}
