// Slice benchmark on Node or Bun: node|bun test/bench-node.mjs SUITE.wasm
import { platformAdapter, loadWasm } from '@beamc/wasm/platform';
import { benchSlices } from './suite.mjs';

const rows = await benchSlices({
  module: await loadWasm(process.argv[2]),
  adapterFor: slice => platformAdapter({ slice }),
  slices: [1, 2, 4, 10, 20].map(targetMs => ({ kind: 'time', targetMs })),
});
console.table(rows);
console.log(JSON.stringify(rows));
