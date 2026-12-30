# beamc reactor in a Durable Object

One Durable Object runs one reactor through [`@beamc/wasm`](../../js/beamc-wasm/README.md).
A POST sends its body to a BEAM host port. The guest replies, and the driver in `beam.mjs`
acknowledges, which starts a 10 ms timer in the guest. The object runs guest timers on
`setTimeout`, which keeps running after the request ends in a Durable Object. String vars and
secrets of the object's environment become `os:getenv/1` variables before the guest starts.

From the repository root, with OTP 29, Node 22 or later and the Rust Wasm target installed:

```sh
cargo build --release -p beamc-driver
cargo build --profile runtime -p beamrt-static --target wasm32-unknown-unknown
(cd js/beamc-wasm && npm ci && npm run build)
cd examples/wasm-workers
npm install --no-package-lock
erlc guest.erl
BEAMC_WASM_MAX_MEMORY=100663296 ../../target/release/beamc \
  --target wasm32-unknown-unknown --emit exe --entry guest:main/0 \
  --runtime ../../target/wasm32-unknown-unknown/runtime/libbeamrt.a \
  -o guest.wasm guest.beam
node test.mjs
npx wrangler dev
```

POST to the local Wrangler URL. Each distinct path selects its own Durable Object.
The example returns `202 Accepted` after the guest accepted the payload. Payloads are limited
to 65,535 bytes, one frame. Recreate the guest after eviction using any application state
saved in Durable Object storage. See [the host contract](../../docs/wasm-host-contract.md).
