#!/usr/bin/env python3
"""ExportBoot.nonempty (proofs/BeamcProofs/Top/Boot.lean): the calls the boot promise covers are started.
usage: xspawn.py <dir>   writes <dir>/xspawn.erl
A program with one function per arity 0..255 (`maxEntryArgs`), xspawn:a<N>/N, each spawned once with N
arguments of `BootArgsHeap.ArgFits` (Top/BootArgsHeap.lean): integers of one word and of more, floats,
atoms, [], local pids, conses and tuples of them, and bitstrings as an argument itself. Argument I of a<N>
is value (N + I) rem 32, so every value stands at the first place and, for N >= 32, at many others. Each
process sends back the arguments it was entered with and main/0 compares them (=:=) with the values built
anew. xcheck.py --expect-calls needs every one of these entries among xprobe.py's records."""
import sys

MAX_ENTRY_ARGS = 255
# value K of v/2; Z is 0 and Q this process's pid, so every value but true, {}, <<>> and the last is built at run time
VALUES = [
    "Z", "Z - 1", "(1 bsl (59 + Z)) - 1", "-(1 bsl (59 + Z))", "1 bsl (59 + Z)", "-(1 bsl (59 + Z)) - 1",
    "(1 bsl (64 + Z)) - 1", "-(1 bsl (200 + Z)) - 7", "(1 bsl (5000 + Z)) + 1",
    "Z + 1.5", "-(Z + 0.0)", "(Z + 1) * 5.0e-324", "(Z + 1) * 1.7976931348623157e308",
    "list_to_atom([$x, $s | integer_to_list(Z)])", "true", "list_to_atom([])",
    "lists_from(Z, 0)", "Q",
    "[Z + 1 | Z + 2]", "lists_from(Z, 40)", "[Q, [Z + 1.5 | ok], {}, [] | 1 bsl (70 + Z)]",
    "{}", "{Z}", "{Q, {Z + 2.5, [a, {1 bsl (90 + Z)}]}, []}", "nest(Z + 500, [])",
    "<<>>", "<<(Z + 5):3>>", "<<(Z + 1), 2, 3>>", "bytes(Z + 64)", "bytes(Z + 65)", "tail(bytes(Z + 300))",
    "{literal, [1, 2.0 | -1]}",
]
assert len(VALUES) == 32


def source():
    out = ["%% written by tools/machev-probe/xspawn.py", "-module(xspawn).",
           "-export([main/0, %s])." % ", ".join("a%d/%d" % (n, n) for n in range(MAX_ENTRY_ARGS + 1)), ""]
    out += ["main() ->", "    register(xspawn, self()),", "    Z = length(registered()) * 0,",
            "    io_line([\"xspawn \", integer_to_list(run(names(), Z, 0)), \" calls came back as made\"]).", ""]
    out += ["run([], _, Done) -> Done;", "run([F | Fs], Z, N) ->", "    P = spawn(xspawn, F, args(0, N, Z)),",
            "    Want = args(0, N, Z),",
            "    receive {P, N, Want1} when Want1 =:= Want -> run(Fs, Z, N + 1);",
            "            {P, N, Other} -> erlang:display({differs, N, Other}), halt(3)",
            "    after 20000 -> erlang:display({no_entry, N}), halt(4) end.", ""]
    out += ["args(N, N, _) -> [];", "args(I, N, Z) -> [v((N + I) rem %d, Z, self()) | args(I + 1, N, Z)]." % len(VALUES), ""]
    out += [";\n".join("v(%d, %s, %s) -> %s" % (k, "Z" if "Z" in v else "_", "Q" if "Q" in v else "_", v) for k, v in enumerate(VALUES)) + ".", ""]
    out += ["lists_from(_, 0) -> [];", "lists_from(Z, N) -> [Z + N | lists_from(Z, N - 1)].", "",
            "nest(0, T) -> T;", "nest(N, T) -> nest(N - 1, {T}).", "",
            "bytes(N) -> list_to_binary([X band 255 || X <- lists_from(0, N)]).", "",
            "tail(B) -> <<_:3, T/bits>> = B, T.", "",
            "io_line(S) -> erlang:display(list_to_atom(binary_to_list(iolist_to_binary(S)))).", ""]
    out += ["names() -> [%s]." % ", ".join("a%d" % n for n in range(MAX_ENTRY_ARGS + 1)), ""]
    for n in range(MAX_ENTRY_ARGS + 1):
        xs = ", ".join("X%d" % i for i in range(n))
        out.append("a%d(%s) -> xspawn ! {self(), %d, [%s]}." % (n, xs, n, xs))
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    with open(sys.argv[1] + "/xspawn.erl", "w") as f:
        f.write(source())
