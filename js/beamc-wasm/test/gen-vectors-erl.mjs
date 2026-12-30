// Writes beamc_wasm_vectors_data.erl: test/vectors.json as Erlang terms in the shape
// beamc_wasm_vectors:parse/1 returns, so the guest needs no JSON decoder.
// node gen-vectors-erl.mjs OUT_DIR
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const { vectors } = JSON.parse(readFileSync(new URL('./vectors.json', import.meta.url), 'utf8'));
const bin = bytes => `<<${[...bytes].join(',')}>>`;
const str = s => bin(new TextEncoder().encode(s));
const hex = h => bin(Buffer.from(h, 'hex'));
const field = ([type, value]) => {
  switch (type) {
    case 'u8': case 'u16': case 'u32': return `{${type}, ${value}}`;
    case 'str': return `{str, ${str(value)}}`;
    case 'strs': return `{strs, [${value.map(str).join(', ')}]}`;
    case 'kv': return `{kv, [${value.map(([k, v]) => `{${str(k)}, ${str(v)}}`).join(', ')}]}`;
    case 'rest': return `{rest, ${hex(value)}}`;
    default: throw new Error(`unknown field type ${type}`);
  }
};
const terms = vectors.map(v => `     {${str(v.name)},\n      [${v.fields.map(field).join(', ')}],\n      ${hex(v.hex)}}`);
writeFileSync(join(process.argv[2], 'beamc_wasm_vectors_data.erl'),
  `%% Generated from test/vectors.json by gen-vectors-erl.mjs.\n-module(beamc_wasm_vectors_data).\n-export([vectors/0]).\n\nvectors() ->\n    [\n${terms.join(',\n')}\n    ].\n`);
