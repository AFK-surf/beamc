#!/usr/bin/env python3
"""U-MODULE-INFO-ETF (RT-MODULE-INFO-ETF): rewrite a .beam's `Attr` chunk to one attribute,
`{sf_etf_tags, V}`, whose ETF uses every tag the certified build admits in reflection ETF
(crates/beamc-core/src/reflection_etf.rs `tag_step`; erlc writes only some of them), so the run
decodes each through beamrt's `module_info_etf` and C9 / the OTP comparison decide it.
usage: etf_attr.py <file.beam> [--refused]   (in place; prints the tags the new chunk holds)
A tag the allowlist admits but beamc's own BEAM decoder refuses (`beam/etf.rs`, a `=> Err(` arm:
99, the legacy textual FLOAT_EXT) never reaches the runtime: every build decodes Attr / CInf with
it first and stops. The chunk leaves those out; `--refused` writes one of them instead, for
run.sh's check that beamc indeed refuses it. Exit 1 when an allowlisted tag is neither in the
chunk nor refused (both lists are read from the sources, not written here)."""
import collections, os, re, struct, sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "../../crates/beamc-core/src/reflection_etf.rs")

def refused():
    """Tags beamc's BEAM decoder rejects outright (crates/beamc-core/src/beam/etf.rs)."""
    src = open(os.path.join(HERE, "../../crates/beamc-core/src/beam/etf.rs")).read()
    return {int(t) for t in re.findall(r"^\s*(\d+)\s*=>\s*Err\(", src, re.M)}

def allowlist():
    src = open(SRC).read()
    body = src[src.index("fn tag_step"):src.index("pub(crate) fn allowed")]
    tags = {int(t) for line in body.splitlines() if "(true" in line for t in re.findall(r"\b(\d+)\b(?=[^=]*=>)", line)}
    # every numeric arm, whatever its line holds: an arm this reading misses (written over two
    # lines, say) shows up here and stops the probe instead of silently leaving its tag out
    arms = {int(t) for line in body.splitlines() if "=>" in line for t in re.findall(r"\b(\d+)\b(?=[^=]*=>)", line)}
    if len(tags) < 10 or arms != tags:
        sys.exit("etf_attr: could not read the allowlist from %s (%d tags, arms %s)" % (SRC, len(tags), sorted(arms - tags)))
    return tags

used = collections.Counter()

def tag(t, body=b""):
    used[t] += 1
    return bytes([t]) + body

def small_int(n): return tag(97, bytes([n]))
def integer(n): return tag(98, struct.pack(">i", n))
def small_big(n):
    s = 1 if n < 0 else 0; m = abs(n); d = m.to_bytes((m.bit_length() + 7) // 8, "little")
    return tag(110, bytes([len(d), s]) + d)
def large_big(n):
    s = 1 if n < 0 else 0; m = abs(n); d = m.to_bytes((m.bit_length() + 7) // 8, "little")
    return tag(111, struct.pack(">I", len(d)) + bytes([s]) + d)
def new_float(x): return tag(70, struct.pack(">d", x))
def old_float(x): return tag(99, ("%.20e" % x).encode().ljust(31, b"\0"))
REFUSED_ONLY = "--refused" in sys.argv
def atom_latin1(s): b = s.encode("latin-1"); return tag(100, struct.pack(">H", len(b)) + b)
def atom_utf8(s): b = s.encode(); return tag(118, struct.pack(">H", len(b)) + b)
def small_atom_latin1(s): b = s.encode("latin-1"); return tag(115, bytes([len(b)]) + b)
def small_atom_utf8(s): b = s.encode(); return tag(119, bytes([len(b)]) + b)
def nil(): return tag(106)
def string(b): return tag(107, struct.pack(">H", len(b)) + b)
def lst(elems, tail): return tag(108, struct.pack(">I", len(elems))) + b"".join(elems) + tail
def small_tuple(elems): return tag(104, bytes([len(elems)])) + b"".join(elems)
def large_tuple(elems): return tag(105, struct.pack(">I", len(elems))) + b"".join(elems)
def binary(b): return tag(109, struct.pack(">I", len(b)) + b)
def bit_binary(b, bits): return tag(77, struct.pack(">I", len(b)) + bytes([bits]) + b)

def value():
    return large_tuple([
        small_int(7), integer(-100000), integer(2**27 - 1),
        small_big(2**70), small_big(-(2**64)), large_big(3**700), large_big(-(7**400)),
        new_float(1.5), *([old_float(2.5)] if REFUSED_ONLY else []),
        atom_latin1("lat\xe9"), atom_utf8("ütf中"), small_atom_latin1("sa\xff"), small_atom_utf8("sué"),
        nil(), string(b"abc"), string(bytes(range(256))),
        lst([small_int(1), small_int(2)], nil()),           # proper
        lst([small_int(1)], small_int(2)),                  # improper: [1|2]
        lst([atom_utf8("x")], binary(b"tail")),             # improper: binary tail
        small_tuple([small_atom_utf8("a"), nil()]), small_tuple([]),
        binary(b""), binary(b"\x01\x02\x03"),
        bit_binary(b"\xff", 1), bit_binary(b"\x12\xe0", 3), bit_binary(b"\x12\x34\xfe", 7),
    ])

def attr_chunk():
    return b"\x83" + lst([small_tuple([small_atom_utf8("sf_etf_tags"), value()])], nil())

def patch(path):
    data = open(path, "rb").read()
    assert data[:4] == b"FOR1" and data[8:12] == b"BEAM", "not an uncompressed BEAM file"
    out, p, done = [b"BEAM"], 12, False
    new = attr_chunk()
    while p < len(data):
        cid, n = data[p:p + 4], struct.unpack(">I", data[p + 4:p + 8])[0]
        body = new if cid == b"Attr" else data[p + 8:p + 8 + n]
        done |= cid == b"Attr"
        out.append(cid + struct.pack(">I", len(body)) + body + b"\0" * (-len(body) % 4))
        p += 8 + n + (-n % 4)
    assert done, "no Attr chunk"
    form = b"".join(out)
    open(path, "wb").write(b"FOR1" + struct.pack(">I", len(form)) + form)

if __name__ == "__main__":
    patch(sys.argv[1])
    want, ref = allowlist(), refused()
    # `--refused` (run.sh's refusal check) writes tag 99 only: another allowlisted tag the decoder
    # refuses would go unchecked, so stop until the check covers it
    if want & ref - {99}:
        sys.exit("etf_attr: allowlisted tags beamc's decoder refuses beyond 99: %s (extend --refused)" % sorted(want & ref - {99}))
    print("etf_attr: %s: Attr holds tags %s" % (sys.argv[1], ", ".join("%d x%d" % kv for kv in sorted(used.items()))))
    if REFUSED_ONLY:
        sys.exit(0)
    missing = sorted(want - set(used) - ref)
    if missing:
        sys.exit("etf_attr: allowlist tags missing from the chunk: %s" % missing)
    print("etf_attr: every allowlisted tag present (%d tags) except those beamc's decoder refuses: %s" %
          (len(want - ref), sorted(want & ref)))
