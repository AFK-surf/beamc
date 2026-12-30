// gen_tcp and gen_udp over the simulated network of sim_net.mjs.
// node sockets.mjs FILE.wasm EXPECTED, where EXPECTED is what the `local` program prints on OTP.
import { strict as assert } from 'node:assert';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { Network, Node } from './sim_net.mjs';

const [file, expected] = process.argv.slice(2);
const module = new WebAssembly.Module(readFileSync(file));

function local(options) {
  const network = new Network(options);
  const node = new Node(network, module, { ip: '10.0.0.1', seed: options.schedule });
  network.run();
  assert.equal(node.exitCode, 0, node.output);
  return node.output;
}

for (const options of [
  { seed: 1, schedule: 0 },
  { seed: 2, schedule: 0, maxDelay: 5, split: true },
  { seed: 3, schedule: 3, maxDelay: 5, split: true },
]) {
  assert.equal(local(options), readFileSync(expected, 'utf8'), JSON.stringify(options));
  console.log(`ok one node, ${JSON.stringify(options)}: as OTP`);
}

const CLIENTS = 3;
function cluster(seed) {
  const network = new Network({ seed, maxDelay: 20, split: true });
  const node = (ip, name, env) => new Node(network, module, { ip, name, env, seed });
  const server = node('10.0.0.1', 'server', { ROLE: 'server', CLIENTS: String(CLIENTS) });
  for (let i = 0; i < CLIENTS; ++i) node(`10.0.0.${i + 2}`, `client${i}`, { ROLE: 'client' });
  network.run();
  for (const { exitCode, output } of network.nodes) assert.equal(exitCode, 0, output);
  assert.equal(server.output, `total ${CLIENTS * 5050}\n`);
  const outputs = network.nodes.map((n) => n.output).join('');
  return createHash('sha256').update(`${network.now} ${outputs}`).digest('hex');
}

const runs = new Set();
for (let seed = 1; seed <= 5; ++seed) {
  const run = cluster(seed);
  assert.equal(cluster(seed), run, `seed ${seed} does not repeat`);
  runs.add(run);
}
assert(runs.size > 1);
console.log(`ok a server and ${CLIENTS} clients: ${runs.size} distinct runs of 5 seeds, each repeatable`);
