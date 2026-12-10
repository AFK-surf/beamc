// A third-party driver written only against the public API: the HostDriver interface and
// @beamc/wasm/protocol. The core does not know this port type. One port is one session:
//
// guest -> host  <<1, Key:str, Value:str>> PUT    <<2, Key:str>> GET
// host -> guest  <<16#81>> STORED                 <<16#82, 1, Value:str>> | <<16#82, 0>> VALUE
import { FrameReader, FrameWriter } from '@beamc/wasm/protocol';

export const KV_PUT = 1;
export const KV_GET = 2;

/** @returns {import('@beamc/wasm').HostDriver} */
export function kvDriver(store = new Map(), names = ['thirdparty:kv/1']) {
  return {
    names,
    // PUT and GET are handled within command(): no frame's data is buffered, queued or
    // written out later, so there are no data ops to charge. (The store itself is the
    // embedder's, as any key-value store is.)
    dataOps: [],
    open() {},
    command(port, payload) {
      const frame = new FrameReader(payload);
      const op = frame.u8();
      if (op === KV_PUT) {
        const key = frame.str();
        store.set(key, frame.str());
        port.deliver(Uint8Array.of(0x81));
      } else if (op === KV_GET) {
        const value = store.get(frame.str());
        const reply = new FrameWriter().u8(0x82);
        port.deliver(value === undefined ? reply.u8(0).finish() : reply.u8(1).str(value).finish());
      } else {
        throw new Error(`unknown kv op ${op}`);
      }
    },
  };
}
