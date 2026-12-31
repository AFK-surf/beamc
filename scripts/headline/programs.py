#!/usr/bin/env python3
"""The headline's `programs` unit: real entry programs built by the certified build into
executables, run, and compared with OTP's `erl` on the same program.

usage: programs.py [--cut-switch] <beamc> <libbeamrt.a> <otp-root> <out.json>
  reads programs.tsv (beside this script) and programs/*.erl; for each entry:
    1. erlc (the OTP's own) compiles its sources;
    2. `beamc --certified --target x86_64-linux --emit exe --entry <entry>` builds it (with the
       OTP lib beams and `--keep-boot start.boot` when the entry boots OTP);
    3. the same build without --certified, so a refusal of the harness itself (a missing
       module, a bad entry) is told apart from a certified-build limit;
    4. the certified executable runs (timeout 20 s), and so does `erl -noshell` on the same
       entry; the program passes when both exit 0 and print the same output.
  One unit row per entry: the commands, exit codes, stderr tails, outputs, and the verdict
  `pass` (counted), `differs` (built and ran, but not as erl did), `certified_rejects` (the
  certified build refuses, the plain build does not: a certified-build limit),
  `harness_rejects` (the plain build refuses too: not a certified-build reading). k = passes,
  n = entries. Exit 0 when every entry was measured; non-zero only when the measurement itself
  could not run (erlc or the files missing).

With --cut-switch the certified build is `beamc --certified --cut-switch` (cut.sh); nothing else differs.

What is compared is the exit code and the output (stdout, then stderr, on both sides), not the
entry's return value: an entry that prints nothing (ok0) only shows the program builds, runs and
exits 0 as erl does. `erl`'s output is compared after dropping what the emulator prints about its own environment
(`=ESOCK WARNING` report lines about a missing libsctp, and carriage returns).
"""
import glob, json, os, re, subprocess, sys, tempfile

build = ['--certified']
if sys.argv[1:2] == ['--cut-switch']:
    build.append(sys.argv.pop(1))
beamc, runtime, otp, out_p = sys.argv[1:5]
here = os.path.dirname(os.path.abspath(__file__))
erlc = os.path.join(otp, 'bin', 'erlc')
erl = os.path.join(otp, 'bin', 'erl')
for p in (beamc, runtime, erlc, erl):
    if not os.path.exists(p):
        sys.exit(f'programs: {p} missing')
TIMEOUT = 20


def entries():
    for line in open(os.path.join(here, 'programs.tsv')):
        if line.startswith('#') or not line.strip():
            continue
        name, entry, srcs, otp_boot, what = line.rstrip('\n').split('\t')
        yield name, entry, srcs.split(), otp_boot == 'yes', what


def sh(cmd, **kw):
    t = kw.pop('timeout', 600)
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=t, **kw)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return None, '', f'timeout after {t} s'


def erl_clean(s):
    lines = []
    for l in s.replace('\r', '').split('\n'):
        if l.startswith('=ESOCK WARNING') or l.startswith('[UNIX-ESSIO]'):
            continue
        lines.append(l)
    return '\n'.join(lines).strip('\n')


def tail(s, n=3):
    return '\n'.join(s.strip().splitlines()[-n:])


units = []
otp_beams = sorted(glob.glob(os.path.join(otp, 'lib', '*', 'ebin', '*.beam')))
boot = os.path.join(otp, 'bin', 'start.boot')
with tempfile.TemporaryDirectory() as d:
    for name, entry, srcs, otp_boot, what in entries():
        wd = os.path.join(d, name)
        os.makedirs(wd)
        rc, _, err = sh([erlc, '-o', wd] + [os.path.join(here, 'programs', s) for s in srcs])
        if rc != 0:
            sys.exit(f'programs: erlc {srcs}: {tail(err)}')
        beams = sorted(glob.glob(os.path.join(wd, '*.beam')))
        mods = [os.path.basename(b)[:-5] for b in beams]
        # An OTP boot runs the program's main/0 the way `erl -s M main -s init stop` does.
        main_mod = srcs[0][:-len('.erl')]  # the program's first source holds main/0
        boot_args = ['-noshell', '-s', main_mod, 'main', '-s', 'init', 'stop']
        extra = (otp_beams + ['--keep-boot', boot] + [x for a in boot_args for x in ('--boot-arg', a)]) if otp_boot else []
        row = {'name': name, 'entry': entry, 'what': what, 'modules': mods, 'otp_boot': otp_boot}
        for mode in ('certified', 'plain'):
            exe = os.path.join(wd, f'{name}.{mode}.exe')
            cmd = [beamc] + (build if mode == 'certified' else []) + [
                '--target', 'x86_64-linux', '--emit', 'exe', '--entry', entry, '--runtime', runtime,
                '-o', exe] + beams + extra
            rc, so, se = sh(cmd)
            row[mode] = {'exit': rc, 'stderr': tail(se), 'built': rc == 0 and os.path.exists(exe)}
            shown = [beamc if c == beamc else c for c in cmd if c not in otp_beams]
            row[mode]['cmd'] = ' '.join(os.path.basename(c) if c in (beamc, runtime) or c.startswith(d) else c for c in shown) + (' <OTP lib beams>' if otp_boot else '')
        if otp_boot:
            ref = [erl, '-pa', wd] + boot_args
        else:
            m, rest = entry.split(':')
            ref = [erl, '-noshell', '-pa', wd, '-eval', f'{m}:{rest.split("/")[0]}(), halt().']
        rc, so, se = sh(ref, timeout=TIMEOUT, cwd=wd)
        row['erl'] = {'exit': rc, 'out': erl_clean(so + se)}
        if row['certified']['built']:
            rc, so, se = sh([os.path.join(wd, f'{name}.certified.exe')], timeout=TIMEOUT, cwd=wd)
            row['run'] = {'exit': rc, 'out': (so + se).replace('\r', '').strip('\n')}
            same = rc == 0 and row['erl']['exit'] == 0 and row['run']['out'] == row['erl']['out']
            row['verdict'] = 'pass' if same else 'differs'
        elif row['plain']['built']:
            row['verdict'] = 'certified_rejects'
        else:
            row['verdict'] = 'harness_rejects'
        units.append(row)

k = sum(u['verdict'] == 'pass' for u in units)
json.dump({
    'definition': 'entry programs (scripts/headline/programs.tsv) the certified build (beamc '
                  f'{" ".join(build)} --emit exe) builds into an executable that runs and prints what '
                  'erl prints on the same entry (stdout then stderr), exit 0 both; the return value is '
                  'not compared, so an entry printing nothing checks only that it runs; k of n',
    'passed': k, 'total': len(units),
    'by_verdict': {v: sum(u['verdict'] == v for u in units) for v in ('pass', 'differs', 'certified_rejects', 'harness_rejects')},
    'units': units,
}, open(out_p, 'w'), indent=1)
print(f'programs: {k}/{len(units)}')
