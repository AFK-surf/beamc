#!/usr/bin/env python3
"""Census units over an OTP tree: mod (each .beam), modclosure (a module and its transitive
import closure), app (truth.py: an app's own modules).
usage: otp_units.py <otp-root> <out-dir>  -> <out-dir>/{mod,modclosure,app}.units (name<TAB>file...)
"""
import glob, os, struct, sys, collections
otp, out = sys.argv[1], sys.argv[2]
beams = sorted(glob.glob(os.path.join(otp, "lib", "*", "ebin", "*.beam")))
def chunks(data):
    assert data[:4] == b'FOR1' and data[8:12] == b'BEAM'
    i, n = 12, len(data)
    while i + 8 <= n:
        cid = data[i:i+4]; ln = struct.unpack('>I', data[i+4:i+8])[0]
        yield cid, data[i+8:i+8+ln]
        i += 8 + ((ln + 3) & ~3)
def imports(path):
    data = open(path, 'rb').read()
    atoms, imp = [], []
    for cid, c in chunks(data):
        if cid in (b'AtU8', b'Atom'):
            cnt = struct.unpack('>i', c[:4])[0]; j = 4; long = cnt < 0; cnt = abs(cnt)
            for _ in range(cnt):
                if long:
                    # compact-term encoded length (OTP 28+): tag byte
                    b = c[j]
                    if b & 0x08 == 0:
                        ln = b >> 4; j += 1
                    elif b & 0x10 == 0:
                        ln = ((b & 0xE0) << 3) | c[j+1]; j += 2
                    else:
                        raise ValueError("long atom")
                else:
                    ln = c[j]; j += 1
                atoms.append(c[j:j+ln].decode('utf-8')); j += ln
        elif cid == b'ImpT':
            cnt = struct.unpack('>I', c[:4])[0]
            for k in range(cnt):
                m, f, a = struct.unpack('>III', c[4+12*k:16+12*k])
                imp.append(m)
    return atoms[0], {atoms[m-1] for m in imp}
by_mod, deps = {}, {}
for b in beams:
    name, imps = imports(b)
    by_mod[name] = b; deps[name] = imps
os.makedirs(out, exist_ok=True)
with open(os.path.join(out, 'mod.units'), 'w') as f:
    for m in sorted(by_mod):
        f.write(f"mod:{m}\t{by_mod[m]}\n")
sizes = []
with open(os.path.join(out, 'modclosure.units'), 'w') as f:
    for m in sorted(by_mod):
        seen, work = {m}, [m]
        while work:
            x = work.pop()
            for y in deps.get(x, ()):
                if y in by_mod and y not in seen:
                    seen.add(y); work.append(y)
        sizes.append(len(seen))
        f.write(f"modclosure:{m}\t" + "\t".join(by_mod[y] for y in sorted(seen)) + "\n")
apps = collections.defaultdict(list)
for b in beams:
    apps[os.path.basename(os.path.dirname(os.path.dirname(b))).rsplit("-", 1)[0]].append(b)
with open(os.path.join(out, 'app.units'), 'w') as f:
    for a in sorted(apps):
        f.write(f"app:{a}\t" + "\t".join(apps[a]) + "\n")
sizes.sort()
print("modules", len(by_mod), "apps", len(apps))
print("closure sizes: min", sizes[0], "median", sizes[len(sizes)//2], "p90", sizes[int(len(sizes)*.9)], "max", sizes[-1], "total", sum(sizes))
