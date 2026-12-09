# beamc reactor in a Durable Object

One Durable Object runs one reactor. A POST sends its body to a BEAM host port, which replies
with a packet the object logs. A host acknowledgement starts a timer in the guest. The object
schedules the deadline with `storage.setAlarm`. It uses a macrotask to yield after `MORE_WORK`.
`reactor.mjs` implements host ABI 2: it admits ports by name, reports guest closes, supplies
random bytes, sets environment variables before initialization and can end a port with
`portExit`.

From the repository root, with OTP 29, Node 24 and the Rust Wasm target installed:

```sh
cargo build --release -p beamc-driver
cargo build --release -p beamrt --target wasm32-unknown-unknown
cd examples/wasm-workers
erlc guest.erl
BEAMC_WASM_MAX_MEMORY=100663296 ../../target/release/beamc \
  --target wasm32-unknown-unknown --emit exe --entry guest:main/0 \
  --runtime ../../target/wasm32-unknown-unknown/release/libbeamrt.a \
  -o guest.wasm guest.beam
node test.mjs
npx wrangler dev
```

POST to the local Wrangler URL. Each distinct path selects its own Durable Object.
The example returns `202 Accepted` after the guest processed the packet. Payloads are limited
to 65,535 bytes. Recreate the guest after eviction using any application state saved in
Durable Object storage. See [the host contract](../../docs/wasm-host-contract.md).
