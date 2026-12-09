import { strict as assert } from "node:assert";
import { readFileSync } from "node:fs";
import { Reactor, REASONS } from "./reactor.mjs";

const module = new WebAssembly.Module(readFileSync(new URL("./guest.wasm", import.meta.url)));
let port;
let now = 100;
let alarm;
let opened;
const packets = [];
const closed = [];
const reactor = new Reactor(module, {
  env: { GREETING: "hi" },
  admit: name => (name === "example" ? REASONS.normal : REASONS.enoent),
  onOpen: dest => { opened = dest; },
  onClosed: dest => closed.push(dest),
  now: () => now,
  setAlarm: at => { alarm = at; },
  deleteAlarm: () => { alarm = undefined; },
  onPacket: (dest, bytes, vm) => {
    packets.push(bytes);
    if (bytes[0] === 0) port = dest;
    if (bytes[0] === 2) vm.deliver(port, Uint8Array.of(3));
  },
});

await reactor.wake();
assert.equal(typeof port, "bigint");
assert.equal(opened, port);
assert.deepEqual(packets[0], Uint8Array.of(0, 104, 105));
assert.equal(alarm, undefined);
reactor.deliver(port, Uint8Array.of(1, 72, 105));
await reactor.wake();
assert.deepEqual(packets[1], Uint8Array.of(2, 72, 105));
assert.equal(alarm, 110);
await reactor.wake();
assert.equal(alarm, 110);
assert.equal(packets.length, 2);
now = 110;
await reactor.wake();
assert.deepEqual(packets[2], Uint8Array.of(4));
assert.equal(alarm, undefined);
reactor.deliver(port, new Uint8Array());
await reactor.wake();
assert.deepEqual(packets[3], Uint8Array.of(5));
reactor.deliver(port, Uint8Array.of(6));
await reactor.wake();
assert.deepEqual(closed, [port]);
assert.equal(reactor.exitCode, 0);
assert.equal(reactor.portExit(port), false, "the guest closed the port");
console.log("reactor ABI v2, env, port delivery, frozen timer, alarm wake and port_closed passed");
