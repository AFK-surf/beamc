#!/usr/bin/env python3
"""Dense-switch corpus: one module per switch, every case key and keys outside the table executed.

Axes: key source (raw bs_match integer of 8/16/32 bits, signed and little-endian included / plain
integer / tuple arity / atom) x smallest key (0 and non-zero) x clause count (5, 6, 7, 12, and
one-hole variants of 6, 7, 12) x every key executed ascending, descending, then shuffled with the
out-of-range keys. Raw keys also come in three shapes (`raw2`): a body `case B of <<K:8,_/binary>>`,
a parser loop `loop(<<K:8, R/binary>>, ...)` and an unaligned read after a 3-bit prefix.
Module `swg_<src>_<fun>` exports main/0, which prints one line per call with
erlang:display({Fun, Input, Outcome}).
usage: switchgen.py <out dir>
"""
import random
import sys
from pathlib import Path

COUNTS = [5, 6, 7, 12]


def keysets(mins):
    out = []
    for m in mins:
        for n in COUNTS:
            out.append((m, list(range(m, m + n))))
            if n >= 6:  # one hole in the middle: still dense (span <= 2n)
                ks = list(range(m, m + n + 1))
                del ks[n // 2]
                out.append((m, ks))
    return out


def body(i, k):
    # Distinct per clause; mix constant and computed results so neither a
    # constant-return table nor a single join swallows the dispatch.
    return f"k{i}_{abs(k)}" if i % 2 else f"{{{i}, X + {k}}}"


def case_expr(var, pats):
    lines = [f"        {p} -> {body(i, k)};" for i, (p, k) in enumerate(pats)]
    lines.append("        _ -> other")
    return f"    case {var} of\n" + "\n".join(lines) + "\n    end"


def gen(src):
    funs, calls = [], []
    rng = random.Random(f"swg-{src}")
    if src == "raw":
        widths = [(8, "unsigned-big"), (16, "unsigned-little"), (32, "unsigned-big"),
                  (8, "signed-big"), (16, "signed-big")]
        n = 0
        for bits, spec in widths:
            signed = spec.startswith("signed")
            mins = [0, 1, 3] + ([-3] if signed else [])
            lo, hi = (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) if signed else (0, (1 << bits) - 1)
            for m, ks in keysets(mins):
                name = f"f{n}"
                n += 1
                pats = [(str(k), k) for k in ks]
                funs.append(f"{name}(<<K:{bits}/{spec}>>, X) ->\n{case_expr('K', pats)}.")
                extra = sorted({min(ks) - 1, max(ks) + 1, lo, hi} | (set(range(min(ks), max(ks))) - set(ks)))
                extra = [e for e in extra if lo <= e <= hi]
                inputs = [f"<<{k}:{bits}/{spec}>>" for k in order(rng, ks, extra)]
                inputs.append("<<1:4>>")  # wrong size: function_clause
                calls.append((name, inputs))
    elif src == "int":
        n = 0
        for m, ks in keysets([0, 1, -2, 100]):
            name = f"f{n}"
            n += 1
            pats = [(str(k), k) for k in ks]
            funs.append(f"{name}(K, X) ->\n{case_expr('K', pats)}.")
            extra = sorted({min(ks) - 1, max(ks) + 1} | (set(range(min(ks), max(ks))) - set(ks)))
            inputs = [str(k) for k in order(rng, ks, extra)]
            inputs += ["z", "0.0", "(1 bsl 70)", "[]"]
            calls.append((name, inputs))
    elif src == "arity":
        n = 0
        for m, ks in keysets([0, 1, 2]):
            name = f"f{n}"
            n += 1
            pats = [("{" + ", ".join(["_"] * k) + "}", k) for k in ks]
            funs.append(f"{name}(T, X) ->\n{case_expr('T', pats)}.")
            extra = sorted({max(ks) + 1} | ({min(ks) - 1} if min(ks) > 0 else set())
                           | (set(range(min(ks), max(ks))) - set(ks)))
            tup = lambda k: "{" + ", ".join(str(j) for j in range(k)) + "}"
            inputs = [tup(k) for k in order(rng, ks, extra)]
            inputs += ["z", "[1]", "3"]
            calls.append((name, inputs))
    elif src == "atom":
        n = 0
        for m, ks in keysets([0, 1]):
            name = f"f{n}"
            n += 1
            pats = [(f"a{k}", k) for k in ks]
            funs.append(f"{name}(K, X) ->\n{case_expr('K', pats)}.")
            extra = [f"a{max(ks) + 1}", "zz"]
            inputs = [f"a{k}" for k in order(rng, ks, [])] + extra + ["0", "{a0}"]
            calls.append((name, inputs))
    else:
        raise SystemExit(f"unknown source {src}")
    return funs, calls


def order(rng, ks, extra):
    a = list(ks)
    b = list(ks)
    rng.shuffle(b)
    # Ascending, then every key again in shuffled order with out-of-range keys mixed in.
    mixed = b + list(extra)
    rng.shuffle(mixed)
    return a + list(reversed(ks)) + mixed


def gen_raw2():
    """Raw bs_match integer keys in body matches and parser loops (not function heads)."""
    funs, calls = [], []
    rng = random.Random("swg-raw2")
    n = 0
    for bits, spec in [(8, "unsigned-big"), (16, "unsigned-big"), (32, "unsigned-little"), (8, "signed-big")]:
        for m, ks in keysets([0, 1]):
            lo, hi = ((-(1 << (bits - 1)), (1 << (bits - 1)) - 1) if spec.startswith("signed")
                      else (0, (1 << bits) - 1))
            extra = sorted({min(ks) - 1, max(ks) + 1} | (set(range(min(ks), max(ks))) - set(ks)))
            extra = [e for e in extra if lo <= e <= hi]
            seq = order(rng, ks, extra)
            pats = [(str(k), k) for k in ks]
            # A: case on a body match, rest discarded
            a = f"f{n}"; n += 1
            funs.append(f"{a}(B, X) ->\n    case B of\n    <<K:{bits}/{spec}, _/binary>> ->\n{case_expr('K', pats)};\n    _ -> nomatch\n    end.")
            calls.append((a, [f"<<{k}:{bits}/{spec}, 9>>" for k in seq] + ["<<>>"]))
            # B: parser loop over one binary holding every key in sequence
            b = f"f{n}"; n += 1
            funs.append(f"{b}(B, X) -> {b}_loop(B, X, []).\n{b}_loop(<<K:{bits}/{spec}, R/binary>>, X, Acc) ->\n    V =\n{case_expr('K', pats)},\n    {b}_loop(R, X, [V | Acc]);\n{b}_loop(_, _, Acc) -> lists:reverse(Acc).")
            calls.append((b, ["<<" + ", ".join(f"{k}:{bits}/{spec}" for k in seq) + ">>"]))
            # C: unaligned read after a 3-bit prefix
            c = f"f{n}"; n += 1
            funs.append(f"{c}(B, X) ->\n    <<_:3, K:{bits}/{spec}, _/bits>> = B,\n{case_expr('K', pats)}.")
            calls.append((c, [f"<<5:3, {k}:{bits}/{spec}, 1:5>>" for k in seq]))
    return funs, calls


def module(mod, funs, calls):
    exports = ", ".join(f"{f}/2" for f, _ in calls)
    call_lines = [f"    t({f}, {idx}, ?MODULE:id({inp}))," for f, inputs in calls for idx, inp in enumerate(inputs)]
    return f"""-module({mod}).
-export([main/0, id/1, {exports}]).
-compile({{no_inline, [{exports}]}}).
id(V) -> V.
t(F, I, V) ->
    R = try ?MODULE:F(V, 7) of Res -> {{ok, Res}} catch C:E -> {{C, E}} end,
    erlang:display({{F, I, R}}).
{chr(10).join(funs)}
main() ->
{chr(10).join(call_lines)}
    ok.
"""


if __name__ == "__main__":
    # One module (one executable) per function: a crash in one cannot hide the others.
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    for src in ["raw", "int", "arity", "atom", "raw2"]:
        funs, calls = gen_raw2() if src == "raw2" else gen(src)
        assert len(funs) == len(calls)
        for fun, call in zip(funs, calls):
            mod = f"swg_{src}_{call[0]}"
            (out / f"{mod}.erl").write_text(module(mod, [fun], [call]))
