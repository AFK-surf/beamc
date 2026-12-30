#!/usr/bin/env python3
"""Three-way comparison of how a dynamic call `M:F/A` resolves: the compiler's tables, beamrt's
builtin registry and OTP 29.1.2.

Inputs: `bif-resolution-dump` (crates/beamc-bench) output, and an OTP 29.1.2 root. The dump's
registry has every BIF family linked; an image links the families its atom table names
(`beamc-driver/src/lib.rs` family selection), a subset, so its fallback class is a subset of the
one reported here. OTP is asked,
for every MFA either side names and every function exported by a module of the OTP release
(each application's ebin plus the preloaded modules), whether `erlang:is_builtin/3` holds and
whether the module exports it.

Resolution of `M:F/A` on each side:
  OTP    bif when erlang:is_builtin(M, F, A); else export when M exports F/A; else undef.
  beamc  (exports.rs choose_target) the builtin when beamrt registers it and it is bif_first;
         else the program's export, when the program links M and M exports F/A; else the
         builtin when beamrt registers it (the fallback class); else undef. erlang:apply/2,3
         are unwrapped by the resolver itself.

Checks (each failure is printed; exit 1 when any fails):
  1. the compiler's BIFS is exactly OTP's is_builtin set over the release plus beamrt's
     OTP_ERLANG_WRAPPERS (rows OTP 29 defines in Erlang; beamrt runs the builtin and answers
     is_builtin false for them, as OTP does);
  2. every OTP builtin resolves to a builtin in beamc (registered and bif_first), apply/2,3 aside;
  3. every bif_first name beamrt does not register is erlang:apply/2,3;
  4. every ADMITTED row is registered and bif_first;
  5. the names that resolve differently from OTP when the program links M are exactly the
     compiler's verified overrides of OTP library code (DIRECT_FAST_BIFS, the closed-world
     overrides and the wrappers: OTP runs M's Erlang export, beamc the builtin) plus beamc's
     own runtime extension module `beamc_rt` where OTP is `undef`.
Reported, not checked: the fallback class (registered, not bif_first), split by what OTP does
with the name: when the program does not link M, beamc runs the builtin where OTP raises undef or
runs M's export.

usage: bif-resolution.py <dump.tsv> <OTP root> [-o report.tsv]
"""
import argparse
import collections
import glob
import os
import subprocess
import sys
import tempfile

ERL = r'''
-module(sfbifres).
-export([main/1]).
main([In, Out]) ->
    {ok, Bin} = file:read_file(In),
    Asked = [list_to_tuple(binary:split(L, <<"\t">>, [global]))
             || L <- binary:split(Bin, <<"\n">>, [global]), L =/= <<>>],
    Mods = lists:usort(erlang:pre_loaded() ++
        [list_to_atom(filename:basename(F, ".beam"))
         || D <- code:get_path(), F <- filelib:wildcard(filename:join(D, "*.beam"))]),
    Exports = lists:append([exports(M) || M <- Mods]),
    Named = [{binary_to_atom(binary:decode_hex(M), utf8), binary_to_atom(binary:decode_hex(F), utf8),
              binary_to_integer(A)} || {M, F, A} <- Asked],
    All = lists:usort(Named ++ Exports),
    Lines = [[hex(M), $\t, hex(F), $\t, integer_to_list(A), $\t,
              flag(erlang:is_builtin(M, F, A)), $\t, flag(lists:member({F, A}, exports_of(M))), $\t,
              flag(lists:member(M, Mods)), $\n] || {M, F, A} <- All],
    ok = file:write_file(Out, Lines).
exports(M) -> [{M, F, A} || {F, A} <- exports_of(M)].
exports_of(M) ->
    case code:ensure_loaded(M) of
        {module, M} -> M:module_info(exports);
        _ -> []
    end.
flag(true) -> "1";
flag(false) -> "0".
hex(A) -> binary:encode_hex(atom_to_binary(A, utf8), lowercase).
'''

APPLY = {(b"erlang".hex(), b"apply".hex(), 2), (b"erlang".hex(), b"apply".hex(), 3)}
BEAMC_EXT_MODS = {b"beamc_rt".hex()}


def name(k):
    m, f, a = k
    return f"{bytes.fromhex(m).decode()}:{bytes.fromhex(f).decode()}/{a}"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dump")
    ap.add_argument("otp")
    ap.add_argument("-o", "--out", help="per-MFA classes, TSV")
    a = ap.parse_args()
    vers = [open(f).read().strip() for f in glob.glob(os.path.join(a.otp, "releases", "*", "OTP_VERSION"))]
    if vers != ["29.1.2"]:
        sys.exit(f"{a.otp}: OTP_VERSION is {vers or 'missing'}, need 29.1.2")

    reg, tables = {}, collections.defaultdict(set)
    for line in open(a.dump):
        f = line.rstrip("\n").split("\t")
        if f[0] == "R":
            reg[(f[1], f[2], int(f[3]))] = (f[4] == "1", f[5] == "1")
        elif f[0] == "C":
            tables[f[1]].add((f[2], f[3], int(f[4])))
        else:
            sys.exit(f"bad dump line: {line!r}")
    for t in ("bifs", "direct_fast", "override", "admitted", "wrapper"):
        if not tables[t]:
            sys.exit(f"dump has no {t} rows")
    asked = set(reg) | set().union(*tables.values())

    with tempfile.TemporaryDirectory(prefix="bifres-") as tmp:
        open(os.path.join(tmp, "sfbifres.erl"), "w").write(ERL)
        open(os.path.join(tmp, "in.tsv"), "w").write("".join(f"{m}\t{f}\t{n}\n" for m, f, n in sorted(asked)))
        subprocess.run([os.path.join(a.otp, "bin", "erlc"), "-o", tmp, os.path.join(tmp, "sfbifres.erl")], check=True)
        subprocess.run([os.path.join(a.otp, "bin", "erl"), "-noshell", "-pa", tmp, "-eval",
                        f'sfbifres:main(["{tmp}/in.tsv", "{tmp}/out.tsv"]), halt().'], check=True)
        otp = {}
        for line in open(os.path.join(tmp, "out.tsv")):
            m, f, n, builtin, exported, known = line.rstrip("\n").split("\t")
            otp[(m, f, int(n))] = (builtin == "1", exported == "1", known == "1")

    first = {k for k, (_, bf) in reg.items() if bf}
    overrides = tables["direct_fast"] | tables["override"]
    bif_first = tables["bifs"] | overrides  # ssa::bifs::bif_first, by its definition
    wrappers = tables["wrapper"]
    otp_bif = {k for k, (b, _, _) in otp.items() if b}
    fails = []

    def check(label, bad):
        print(f"{label}: {'ok' if not bad else f'{len(bad)} FAIL'}")
        for k in sorted(bad):
            fails.append(f"{label}\t{name(k)}")
            print(f"  {name(k)}")

    check("1 BIFS = OTP is_builtin + wrappers (BIFS not builtin in OTP)", tables["bifs"] - otp_bif - wrappers)
    check("1 BIFS = OTP is_builtin + wrappers (OTP builtin not in BIFS)", otp_bif - tables["bifs"])
    check("1 BIFS = OTP is_builtin + wrappers (wrapper builtin in OTP or not in BIFS)",
          {k for k in wrappers if k in otp_bif or k not in tables["bifs"]})
    check("2 OTP builtin resolves to a beamc builtin", {k for k in otp_bif - APPLY if k not in first})
    check("3 bif_first names beamrt registers", {k for k in bif_first - APPLY if k not in reg})
    check("3' the dump's bif_first flag is BIFS + overrides", first ^ (bif_first & set(reg)))
    check("4 ADMITTED registered and bif_first", {k for k in tables["admitted"] if k not in first})

    def otp_class(k):
        b, e, _ = otp.get(k, (False, False, False))
        return "bif" if b else "export" if e else "undef"

    def beamc_class(k, linked):
        if k in APPLY:
            return "bif"
        if k in reg and reg[k][1]:
            return "bif"
        if linked and otp.get(k, (False, False, False))[1]:
            return "export"
        return "bif" if k in reg else "undef"

    every = set(otp) | set(reg)
    linked_diff = {k for k in every if otp_class(k) != beamc_class(k, True)}
    beamc_ext = {k for k in linked_diff if k[0] in BEAMC_EXT_MODS and otp_class(k) == "undef"}
    check("5 linked-module differences are the verified overrides (other)",
          linked_diff - overrides - wrappers - beamc_ext)
    check("5 linked-module differences are the verified overrides (override not differing)",
          (overrides | wrappers) - linked_diff)

    print("beamc runtime extensions (OTP undef): "
          f"{len(beamc_ext)}: " + " ".join(name(k) for k in sorted(beamc_ext)))
    print("erlang:apply/2,3 (unwrapped by the resolver, not a builtin; ApplyNameN): "
          + ", ".join(f"{name(k)} OTP {otp_class(k)} registered {int(k in reg)}" for k in sorted(APPLY)))
    fallback = sorted(k for k, (_, bf) in reg.items() if not bf)
    by = collections.defaultdict(list)
    for k in fallback:
        by[otp_class(k)].append(k)
    print(f"fallback class (registered, not bif_first): {len(fallback)}: "
          + ", ".join(f"OTP {c} {len(v)}" for c, v in sorted(by.items())))
    for c, v in sorted(by.items()):
        print(f"  OTP {c}: " + " ".join(name(k) for k in v[:40]) + (" ..." if len(v) > 40 else ""))
    print(f"#BIFRES registered={len(reg)} bif_first={len(first)} bifs={len(tables['bifs'])} "
          f"otp_builtin={len(otp_bif)} overrides={len(overrides)} wrappers={len(wrappers)} admitted={len(tables['admitted'])} "
          f"fallback={len(fallback)} otp_mfas={len(otp)} fail={len(fails)}")
    if a.out:
        with open(a.out, "w") as o:
            o.write("# mfa\totp\tbeamc_linked\tbeamc_unlinked\tregistered\tbif_first\tfamily\n")
            for k in sorted(every):
                r = reg.get(k)
                o.write(f"{name(k)}\t{otp_class(k)}\t{beamc_class(k, True)}\t{beamc_class(k, False)}\t"
                        f"{int(r is not None)}\t{int(bool(r and r[1]))}\t{int(bool(r and r[0]))}\n")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
