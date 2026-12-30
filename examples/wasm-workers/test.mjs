// Runs the example's guest and driver on Node with @beamc/wasm.
import { strict as assert } from 'node:assert';
import { createReactor } from '@beamc/wasm';
import { loadWasm, nodeAdapter } from '@beamc/wasm/node';
import { exampleDriver } from './beam.mjs';

const driver = exampleDriver();
// Record the timer baseline right before beam.mjs synchronously sends <<3>> inside command(),
// not after `await reply` resumes on a later microtask.
let acknowledged;
const onCommand = driver.command;
driver.command = (port, packet) => {
  if (packet[0] === 2) acknowledged = performance.now();
  onCommand(port, packet);
};
const greeting = driver.next();
const reactor = await createReactor(await loadWasm(new URL('./guest.wasm', import.meta.url)), {
  adapter: nodeAdapter(),
  drivers: [driver],
  env: { GREETING: 'hi' },
});
assert.deepEqual(await greeting, Uint8Array.of(0, 104, 105));
assert.equal(driver.greeting, 'hi', 'the variable reached the guest before its first step');

let reply = driver.next();
assert(driver.port.deliver(Uint8Array.of(1, 72, 105)));
assert.deepEqual(await reply, Uint8Array.of(2, 72, 105));
assert.notEqual(acknowledged, undefined, '<<2>> triggered the synchronous <<3>> acknowledgement');
// The driver acknowledged with <<3>>; the guest answers after its 10 ms timer.
reply = driver.next();
assert.equal(reactor.state === 'waiting' || reactor.state === 'running', true);
assert.deepEqual(await reply, Uint8Array.of(4));
assert(performance.now() - acknowledged >= 9, 'the guest timer fired after 10 ms');

reply = driver.next();
assert(driver.port.deliver(new Uint8Array()));
assert.deepEqual(await reply, Uint8Array.of(5));
assert(driver.port.deliver(Uint8Array.of(6)));
assert.equal(await reactor.exited, 0);
assert.equal(driver.closed, 'guest');
assert.equal(driver.port.isOpen, false);
assert.equal(driver.port.deliver(Uint8Array.of(1)), false, 'a closed port refuses packets');
console.log('example: env before init, port delivery, guest timer, guest close and exit passed on @beamc/wasm');
