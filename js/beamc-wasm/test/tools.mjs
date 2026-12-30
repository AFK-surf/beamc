// Test-only helpers for the harnesses: bundling with esbuild and process control.
// The package itself has no dependencies; esbuild, Playwright and workerd are test tools
// located through environment variables or npx.
import { spawn, spawnSync } from 'node:child_process';

export const ESBUILD_VERSION = '0.28.2';

/** The esbuild command: $ESBUILD, or npx with a pinned version. */
function esbuildCommand() {
  return process.env.ESBUILD ? [process.env.ESBUILD] : ['npx', '--yes', `esbuild@${ESBUILD_VERSION}`];
}

export function bundle(entry, outfile, { platform, conditions = [], external = [], loader = {} }) {
  const [command, ...prefix] = esbuildCommand();
  const args = [
    ...prefix, entry, '--bundle', '--format=esm', `--platform=${platform}`, `--outfile=${outfile}`,
    '--log-level=warning',
    ...(conditions.length ? [`--conditions=${conditions.join(',')}`] : []),
    ...external.map(item => `--external:${item}`),
    ...Object.entries(loader).map(([ext, kind]) => `--loader:${ext}=${kind}`),
  ];
  const result = spawnSync(command, args, { stdio: ['ignore', 'inherit', 'inherit'] });
  if (result.status !== 0) throw new Error(`esbuild failed for ${entry}`);
}

/** Starts a child process and returns it with a promise of its exit. */
export function start(command, args, options = {}) {
  const child = spawn(command, args, { stdio: ['ignore', 'pipe', 'pipe'], ...options });
  child.exited = new Promise(resolve => child.on('exit', (code, signal) => resolve({ code, signal })));
  return child;
}

export function printReport(label, report) {
  for (const result of report.results ?? []) {
    console.error(`${result.ok ? 'ok' : 'FAIL'} [${label}] ${result.name} (${result.ms} ms)` +
      `${result.note ? ` [${result.note}]` : ''}${result.metrics ? ` ${JSON.stringify(result.metrics)}` : ''}` +
      `${result.error ? `\n${result.error}` : ''}`);
  }
  if (report.error) console.error(`FAIL [${label}] ${report.error}`);
}
