#!/usr/bin/env python3
"""
Pipeline B: 3-Way Differential Fuzzing of:
  1. Real OTP 29.1.2 `erl` (`beam.smp`)
  2. Lean `beam_diff_runner` (`beamc_core::beam::decode_module` + the top-level theorem's source
     semantics `LiftGuard.projectSource` / `sourceStep`)
  3. Native `beamc` + `libbeamrt.a` executables

Generates diverse, valid OTP 29 Erlang modules, compiles them once with OTP 29.1.2
to real `.beam` bytecode, feeds the exact same `.beam` files to all three engines,
and reports exact 3-way agreement, any semantic divergences with minimal `.erl`
reproducers, BEAM opcode coverage, and exact `DecodeBridge` skip statistics.
"""

import argparse
import collections
import concurrent.futures
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

OPCODE_NAMES = {
    1: "label", 2: "func_info", 3: "int_code_end", 4: "call", 5: "call_last",
    6: "call_only", 7: "call_ext", 8: "call_ext_last", 9: "bif0", 10: "bif1",
    11: "bif2", 12: "allocate", 13: "allocate_heap", 16: "test_heap", 17: "init",
    18: "deallocate", 19: "return", 20: "send", 21: "remove_message",
    22: "timeout", 23: "loop_rec", 24: "loop_rec_end", 25: "wait",
    26: "wait_timeout", 39: "is_lt", 40: "is_ge", 41: "is_eq", 42: "is_ne",
    43: "is_eq_exact", 44: "is_ne_exact", 45: "is_integer", 46: "is_float",
    47: "is_number", 48: "is_atom", 49: "is_pid", 50: "is_reference",
    51: "is_port", 52: "is_nil", 53: "is_binary", 55: "is_list",
    56: "is_nonempty_list", 57: "is_tuple", 58: "test_arity", 59: "select_val",
    60: "select_tuple_arity", 61: "jump", 62: "catch", 63: "catch_end",
    64: "move", 65: "get_list", 66: "get_tuple_element", 69: "put_list",
    72: "badmatch", 73: "if_end", 74: "case_end", 75: "call_fun",
    78: "call_ext_only", 104: "try", 105: "try_end", 106: "try_case",
    107: "try_case_end", 108: "raise", 112: "apply", 113: "apply_last",
    114: "is_boolean", 115: "is_function2", 117: "bs_get_integer2",
    119: "bs_get_binary2", 120: "bs_skip_bits2", 121: "bs_test_tail2",
    124: "gc_bif1", 125: "gc_bif2", 129: "is_bitstr", 131: "bs_test_unit",
    132: "bs_match_string", 136: "trim", 152: "gc_bif3", 153: "line",
    154: "put_map_assoc", 155: "put_map_exact", 156: "is_map",
    157: "has_map_fields", 158: "get_map_elements", 159: "is_tagged_tuple",
    160: "build_stacktrace", 161: "raw_raise", 162: "get_hd", 163: "get_tl",
    164: "put_tuple2", 165: "bs_get_tail", 166: "bs_start_match3",
    167: "bs_get_position", 168: "bs_set_position", 169: "swap",
    170: "bs_start_match4", 171: "make_fun3", 172: "init_yregs",
    173: "recv_marker_bind", 174: "recv_marker_clear",
    175: "recv_marker_reserve", 176: "recv_marker_use",
    177: "bs_create_bin", 178: "call_fun2", 181: "update_record",
    182: "bs_match", 183: "executable_line", 184: "debug_line", 185: "bif3",
    188: "get_record_elements", 189: "put_record",
}

INT_POOL = [
    0, 1, -1, 2, -2, 3, -3, 7, -7, 15, 16, 42, -42, 127, -128, 255, 256,
    65535, -65536, (1 << 31) - 1, -(1 << 31), (1 << 32),
    (1 << 58), -(1 << 58), (1 << 59) - 1, -(1 << 59), (1 << 59), -(1 << 59) - 1,
    (1 << 63) - 1, -(1 << 63), (1 << 64) + 17, -(1 << 64) - 19,
    (1 << 100) + 12345, -(1 << 100) - 54321,
]

ATOM_POOL = ["alpha", "beta", "gamma", "delta", "ok", "err", "foo", "bar", "z_last"]


def pick_int(rng: random.Random) -> int:
    if rng.random() < 0.75:
        return rng.choice(INT_POOL)
    return rng.randint(-(1 << 70), (1 << 70))


def gen_module(idx: int, rng: random.Random, include_probes: bool = True):
    """Generate (mod_name, category, erl_source)."""
    mod = f"df_m_{idx:04d}"

    # ~6% of modules intentionally exercise opcodes outside DecodeBridge's current subset
    # (select_val, put_tuple2, put_list, badmatch) so skip statistics are exercised honestly.
    if include_probes and (idx % 17 == 16):
        probe_kind = (idx // 17) % 4
        if probe_kind == 0:
            v = rng.choice([1, 2, 3, 4, 5, 99])
            src = f"""-module({mod}).
-export([run/0, f/1]).
-compile({{no_inline, [{{f, 1}}]}}).
f(1) -> one;
f(2) -> two;
f(3) -> three;
f(4) -> four;
f(5) -> five;
f(_) -> other.
run() -> f({v}).
"""
            return mod, "probe_select_val", src
        elif probe_kind == 1:
            a, b = pick_int(rng), pick_int(rng)
            src = f"""-module({mod}).
-export([run/0, f/2]).
-compile({{no_inline, [{{f, 2}}]}}).
f(A, B) -> {{A + 1, B - 1, A * B}}.
run() -> f({a}, {b}).
"""
            return mod, "probe_put_tuple2", src
        elif probe_kind == 2:
            a, b = pick_int(rng), pick_int(rng)
            src = f"""-module({mod}).
-export([run/0, f/2]).
-compile({{no_inline, [{{f, 2}}]}}).
f(A, B) -> [A + 1, B - 1 | [A]].
run() -> f({a}, {b}).
"""
            return mod, "probe_put_list", src
        else:
            a = rng.choice([1, 2, 3])
            src = f"""-module({mod}).
-export([run/0, f/1]).
-compile({{no_inline, [{{f, 1}}]}}).
f(X) ->
    1 = X,
    matched.
run() -> f({a}).
"""
            return mod, "probe_badmatch", src

    cat = idx % 12

    if cat == 0:
        # Arithmetic & overflow (+, -, *, div, rem, abs, unary -, bignums)
        a, b, c = pick_int(rng), pick_int(rng), pick_int(rng)
        sub = rng.randrange(4)
        if sub == 0:
            body = "((A + B) * (B - C)) + (A - C)"
        elif sub == 1:
            d = rng.choice([0, 1, -1, 2, -2, 7, -13, (1 << 60) + 3])
            body = f"(A div {d}) + (B rem {d if d != 0 else 3})"
        elif sub == 2:
            body = "erlang:abs(A - B) + (-C) + (+A)"
        else:
            body = "(A * B) - (B * C) + (A + C)"
        src = f"""-module({mod}).
-export([run/0, f/3]).
-compile({{no_inline, [{{f, 3}}]}}).
f(A, B, C) -> {body}.
run() -> f({a}, {b}, {c}).
"""
        return mod, "arith_overflow", src

    elif cat == 1:
        # Comparisons (==, /=, =:=, =/=, <, >=, >, =<, min, max, int vs float, atoms)
        sub = rng.randrange(4)
        if sub == 0:
            a, b = pick_int(rng), pick_int(rng)
            op = rng.choice(["<", ">=", "==", "/=", "=:=", "=/=", ">", "=<"])
            src = f"""-module({mod}).
-export([run/0, f/2]).
-compile({{no_inline, [{{f, 2}}]}}).
f(A, B) ->
    case A {op} B of
        true -> yes;
        false -> no
    end.
run() -> f({a}, {b}).
"""
        elif sub == 1:
            # Mixed int vs float comparisons!
            n = rng.choice([0, 1, -1, 2, 42, (1 << 53), (1 << 53) + 1])
            fv = rng.choice(["0.0", "-0.0", "1.0", "-1.0", "2.0", "42.0", "42.5", "9007199254740992.0"])
            op = rng.choice(["==", "/=", "=:=", "=/=", "<", ">="])
            src = f"""-module({mod}).
-export([run/0, f/2]).
-compile({{no_inline, [{{f, 2}}]}}).
f(A, B) ->
    case A {op} B of
        true -> t_branch;
        false -> f_branch
    end.
run() -> f({n}, {fv}).
"""
        elif sub == 2:
            a1, a2 = rng.choice(ATOM_POOL), rng.choice(ATOM_POOL)
            op = rng.choice(["<", ">=", "==", "=:=", "=/="])
            src = f"""-module({mod}).
-export([run/0, f/2]).
-compile({{no_inline, [{{f, 2}}]}}).
f(A, B) ->
    case A {op} B of
        true -> left;
        false -> right
    end.
run() -> f({a1}, {a2}).
"""
        else:
            a, b = pick_int(rng), pick_int(rng)
            src = f"""-module({mod}).
-export([run/0, f/2]).
-compile({{no_inline, [{{f, 2}}]}}).
f(A, B) -> erlang:max(A, B) - erlang:min(A, B).
run() -> f({a}, {b}).
"""
        return mod, "comparisons", src

    elif cat == 2:
        # Bitwise operations (band, bor, bxor, bnot, bsl, bsr) including negative & bignums
        a, b = pick_int(rng), pick_int(rng)
        sh1 = rng.choice([0, 1, 2, 7, 16, 31, 59, 64, -1, -7, -64])
        sh2 = rng.choice([0, 1, 3, 8, 32, 60, -2, -16])
        src = f"""-module({mod}).
-export([run/0, f/2]).
-compile({{no_inline, [{{f, 2}}]}}).
f(A, B) ->
    X = (A band B) bor (A bxor (bnot B)),
    (X bsl {sh1}) bxor (A bsr {sh2}).
run() -> f({a}, {b}).
"""
        return mod, "bitwise", src

    elif cat == 3:
        # Maps (put_map_assoc, put_map_exact, get_map_elements, has_map_fields, map_size, map_get, badkey/badmap)
        a, b, c = pick_int(rng), pick_int(rng), pick_int(rng)
        k1, k2, k3 = rng.sample(ATOM_POOL, 3)
        sub = rng.randrange(4)
        if sub == 0:
            src = f"""-module({mod}).
-export([run/0, f/3]).
-compile({{no_inline, [{{f, 3}}]}}).
f(A, B, C) ->
    M1 = #{{{k1} => A, {k2} => B}},
    M2 = M1#{{{k1} := A + C, {k3} => C}},
    case M2 of
        #{{{k1} := V1, {k2} := V2, {k3} := V3}} -> V1 + V2 + V3;
        _ -> miss
    end.
run() -> f({a}, {b}, {c}).
"""
        elif sub == 1:
            # Map exact update on missing key -> {badkey, ...} caught or uncaught
            src = f"""-module({mod}).
-export([run/0, f/2]).
-compile({{no_inline, [{{f, 2}}]}}).
f(A, B) ->
    M = #{{{k1} => A}},
    M#{{{k2} := B}}.
run() -> f({a}, {b}).
"""
        elif sub == 2:
            # Map BIFs: map_size, map_get, is_map_key
            src = f"""-module({mod}).
-export([run/0, f/2]).
-compile({{no_inline, [{{f, 2}}]}}).
f(A, B) ->
    M = #{{{k1} => A, {k2} => B}},
    case erlang:is_map_key({k1}, M) of
        true -> erlang:map_get({k1}, M) + erlang:map_size(M);
        false -> 0
    end.
run() -> f({a}, {b}).
"""
        else:
            # Badmap error
            src = f"""-module({mod}).
-export([run/0, f/1]).
-compile({{no_inline, [{{f, 1}}]}}).
f(X) -> X#{{{k1} => 1}}.
run() -> f({a}).
"""
        return mod, "maps", src

    elif cat == 4:
        # Closures (make_fun3 + call_fun2, captured envs, nested closures, badfun/badarity)
        a, b, c = pick_int(rng), pick_int(rng), pick_int(rng)
        sub = rng.randrange(4)
        if sub == 0:
            src = f"""-module({mod}).
-export([run/0, apply1/2, f/3]).
-compile({{no_inline, [{{apply1, 2}}, {{f, 3}}]}}).
apply1(Fn, X) -> Fn(X).
f(A, B, C) ->
    Fn = fun(X) -> (X + A) * B - C end,
    apply1(Fn, A + 3).
run() -> f({a}, {b}, {c}).
"""
        elif sub == 1:
            src = f"""-module({mod}).
-export([run/0, apply2/3, f/2]).
-compile({{no_inline, [{{apply2, 3}}, {{f, 2}}]}}).
apply2(Fn, X, Y) -> Fn(X, Y).
f(A, B) ->
    Fn = fun(X, Y) -> (X - Y) + A end,
    apply2(Fn, A, B).
run() -> f({a}, {b}).
"""
        elif sub == 2:
            # Non-fun call -> {badfun, ...}
            src = f"""-module({mod}).
-export([run/0, call_it/2]).
-compile({{no_inline, [{{call_it, 2}}]}}).
call_it(F, X) -> F(X).
run() -> call_it({a}, {b}).
"""
        else:
            # Exported fun fun ?MODULE:helper/1
            src = f"""-module({mod}).
-export([run/0, helper/1, invoke/2]).
-compile({{no_inline, [{{helper, 1}}, {{invoke, 2}}]}}).
helper(X) -> X * 3 + 1.
invoke(F, X) -> F(X).
run() -> invoke(fun {mod}:helper/1, {a}).
"""
        return mod, "closures", src

    elif cat == 5:
        # Local calls, tail recursion, external calls, dynamic apply/3
        n = rng.randint(1, 25)
        a = pick_int(rng)
        sub = rng.randrange(4)
        if sub == 0:
            src = f"""-module({mod}).
-export([run/0, loop/2]).
-compile({{no_inline, [{{loop, 2}}]}}).
loop(0, Acc) -> Acc;
loop(N, Acc) -> loop(N - 1, Acc + N).
run() -> loop({n}, {a}).
"""
        elif sub == 1:
            # Non-tail recursion / frame preservation
            m = rng.randint(1, 10)
            src = f"""-module({mod}).
-export([run/0, rec/1, bump/1]).
-compile({{no_inline, [{{rec, 1}}, {{bump, 1}}]}}).
bump(X) -> X + 2.
rec(0) -> 1;
rec(N) -> bump(rec(N - 1)) + N.
run() -> rec({m}).
"""
        elif sub == 2:
            # External self call + dynamic apply
            src = f"""-module({mod}).
-export([run/0, ext/2, dyn/3]).
-compile({{no_inline, [{{ext, 2}}, {{dyn, 3}}]}}).
ext(X, Y) -> X + Y * 2.
dyn(M, F, X) -> M:F(X, 5).
run() -> {mod}:ext(dyn({mod}, ext, {a}), 7).
"""
        else:
            # Mutual tail recursion
            src = f"""-module({mod}).
-export([run/0, even/1, odd/1]).
-compile({{no_inline, [{{even, 1}}, {{odd, 1}}]}}).
even(0) -> true;
even(N) -> odd(N - 1).
odd(0) -> false;
odd(N) -> even(N - 1).
run() -> even({n}).
"""
        return mod, "calls_tco", src

    elif cat in (6, 7):
        # Binary construction (bs_create_bin) and matching (bs_start_match4 / bs_match / bs_get_*)
        sub = rng.randrange(6)
        if sub == 0:
            v1 = rng.randint(-32768, 65535)
            v2 = rng.randint(-32768, 65535)
            v3 = rng.randint(0, 15)
            s1 = rng.choice(["unsigned-big", "signed-big", "unsigned-little", "signed-little"])
            s2 = rng.choice(["unsigned-big", "signed-big", "unsigned-little", "signed-little"])
            src = f"""-module({mod}).
-export([run/0, f/3]).
-compile({{no_inline, [{{f, 3}}]}}).
f(A, B, C) ->
    Bin = <<A:16/{s1}, B:16/{s2}, C:4>>,
    case Bin of
        <<X:16/{s1}, Y:16/{s2}, Z:4>> -> X + Y + Z;
        _ -> no_match
    end.
run() -> f({v1}, {v2}, {v3}).
"""
        elif sub == 1:
            # Non-byte-aligned bit widths (3, 5, 11, 13 bits) + tail extraction
            v1 = rng.randint(0, 2000)
            v2 = rng.randint(-1000, 1000)
            src = f"""-module({mod}).
-export([run/0, f/2]).
-compile({{no_inline, [{{f, 2}}]}}).
f(A, B) ->
    Bin = <<A:11/unsigned-big, B:13/signed-little, 5:3, 16#AB:8>>,
    case Bin of
        <<X:11/unsigned-big, Y:13/signed-little, Rest/bitstring>> ->
            X + Y + erlang:bit_size(Rest);
        _ -> bad
    end.
run() -> f({v1}, {v2}).
"""
        elif sub == 2:
            # Binary literal string prefix matching + skip + byte_size
            a = rng.randint(0, 255)
            b = rng.randint(0, 65535)
            src = f"""-module({mod}).
-export([run/0, f/2]).
-compile({{no_inline, [{{f, 2}}]}}).
f(A, B) ->
    Bin = <<"BEAM", A:8, B:16/big, 99:8>>,
    case Bin of
        <<"BEAM", _:8, Mid:16/big, Last:8>> -> Mid + Last;
        _ -> miss
    end.
run() -> f({a}, {b}).
"""
        elif sub == 3:
            # UTF-8 / UTF-16 / UTF-32 encoding in bs_create_bin + bit_size
            cp = rng.choice([65, 127, 128, 233, 20013, 0x1F600])
            enc = rng.choice(["utf8", "utf16-big", "utf16-little", "utf32-big", "utf32-little"])
            src = f"""-module({mod}).
-export([run/0, f/1]).
-compile({{no_inline, [{{f, 1}}]}}).
f(Cp) ->
    <<Cp/{enc}, 42:8>>.
run() -> f({cp}).
"""
        elif sub == 4:
            # Float segments (16/32/64-bit IEEE binary float in bs_create_bin, from float and int!)
            val = rng.choice(["0.0", "-0.0", "1.0", "-1.5", "0.5", "3.25", "65504.0", "0.00006103515625",
                              "0", "1", "-42", "16777217", "9007199254740993"])
            w = rng.choice([16, 32, 64])
            endn = rng.choice(["big", "little"])
            src = f"""-module({mod}).
-export([run/0, f/1]).
-compile({{no_inline, [{{f, 1}}]}}).
f(V) ->
    <<V:{w}/float-{endn}>>.
run() -> f({val}).
"""
        else:
            # Dynamic-width integer segment & binary append
            w = rng.choice([0, 1, 7, 8, 12, 16, 24, 32])
            val = rng.randint(-100000, 100000)
            endn = rng.choice(["big", "little"])
            src = f"""-module({mod}).
-export([run/0, f/2]).
-compile({{no_inline, [{{f, 2}}]}}).
f(V, W) ->
    P = <<1, 2>>,
    <<P/binary, V:W/{endn}>>.
run() -> f({val}, {w}).
"""
        return mod, "binary_ops", src

    elif cat == 8:
        # try / catch / raise / raw_raise / old catch / try_case_end
        a = pick_int(rng)
        sub = rng.randrange(5)
        if sub == 0:
            cls = rng.choice(["throw", "error", "exit"])
            src = f"""-module({mod}).
-export([run/0, f/1]).
-compile({{no_inline, [{{f, 1}}]}}).
f(X) ->
    try
        erlang:{cls}(X + 1)
    catch
        throw:R -> R + 10;
        error:R -> R + 20;
        exit:R -> R + 30
    end.
run() -> f({a}).
"""
        elif sub == 1:
            # raw_raise re-raising original exception class/reason!
            cls = rng.choice(["throw", "error", "exit"])
            src = f"""-module({mod}).
-export([run/0, inner/1, outer/1]).
-compile({{no_inline, [{{inner, 1}}, {{outer, 1}}]}}).
inner(X) ->
    try
        erlang:{cls}(X)
    catch
        C:R:S -> erlang:raise(C, R, S)
    end.
outer(X) ->
    try inner(X)
    catch
        throw:V -> V + 100;
        error:V -> V + 200;
        exit:V -> V + 300
    end.
run() -> outer({a}).
"""
        elif sub == 2:
            # Unmatched try/catch re-raises automatically (reRaise)
            src = f"""-module({mod}).
-export([run/0, inner/1, outer/1]).
-compile({{no_inline, [{{inner, 1}}, {{outer, 1}}]}}).
inner(X) ->
    try erlang:throw(X)
    catch error:_ -> wrong
    end.
outer(X) ->
    try inner(X)
    catch throw:V -> V + 7
    end.
run() -> outer({a}).
"""
        elif sub == 3:
            # Old-style catch with throw / exit
            cls = rng.choice(["throw", "exit"])
            src = f"""-module({mod}).
-export([run/0, f/1]).
-compile({{no_inline, [{{f, 1}}]}}).
f(X) -> catch erlang:{cls}(X).
run() -> f({a}).
"""
        else:
            # try ... of ... catch (try_case_end -> {try_clause, V})
            src = f"""-module({mod}).
-export([run/0, f/1]).
-compile({{no_inline, [{{f, 1}}]}}).
f(X) ->
    try X + 1 of
        0 -> zero
    catch
        error:R -> R
    end.
run() -> f({a}).
"""
        return mod, "try_catch_raise", src

    elif cat == 9:
        # receive / selective receive / after 0 timeout / mailbox preservation
        a1, a2, a3 = rng.sample(ATOM_POOL, 3)
        sub = rng.randrange(3)
        if sub == 0:
            src = f"""-module({mod}).
-export([run/0, f/0]).
-compile({{no_inline, [{{f, 0}}]}}).
f() ->
    self() ! {a1},
    self() ! {a2},
    self() ! {a3},
    R1 = receive {a2} -> matched_second after 0 -> miss end,
    R2 = receive {a1} -> matched_first after 0 -> miss end,
    case R1 =:= matched_second of
        true -> R2;
        false -> bad
    end.
run() -> f().
"""
        elif sub == 1:
            # Selective receive timeout (after 0) when message doesn't match
            src = f"""-module({mod}).
-export([run/0, f/0]).
-compile({{no_inline, [{{f, 0}}]}}).
f() ->
    self() ! {a1},
    receive
        {a2} -> unexpected
    after 0 ->
        receive
            {a1} -> got_after_timeout
        after 0 ->
            lost_msg
        end
    end.
run() -> f().
"""
        else:
            # Receive integer matching
            v = rng.randint(1, 50)
            src = f"""-module({mod}).
-export([run/0, f/1]).
-compile({{no_inline, [{{f, 1}}]}}).
f(X) ->
    self() ! (X + 1),
    self() ! X,
    receive
        X -> X * 10
    after 0 ->
        -1
    end.
run() -> f({v}).
"""
        return mod, "receive_selective", src

    elif cat == 10:
        # Tuples & lists via literal terms + BIFs (element, setelement, make_tuple, hd, tl, length, ++, --)
        a, b = pick_int(rng), pick_int(rng)
        sub = rng.randrange(3)
        if sub == 0:
            idx1 = rng.randint(1, 4)
            src = f"""-module({mod}).
-export([run/0, f/2]).
-compile({{no_inline, [{{f, 2}}]}}).
f(A, B) ->
    T1 = erlang:make_tuple(4, A),
    T2 = erlang:setelement({idx1}, T1, B),
    erlang:element({idx1}, T2) + erlang:tuple_size(T2).
run() -> f({a}, {b}).
"""
        elif sub == 1:
            src = f"""-module({mod}).
-export([run/0, f/1]).
-compile({{no_inline, [{{f, 1}}]}}).
f(X) ->
    L1 = [1, 2, 3] ++ [4, 5],
    L2 = L1 -- [2, 4],
    erlang:hd(L2) + erlang:length(erlang:tl(L2)) + X.
run() -> f({a}).
"""
        else:
            src = f"""-module({mod}).
-export([run/0, f/1]).
-compile({{no_inline, [{{f, 1}}]}}).
f(X) ->
    T = erlang:setelement(2, {{10, 20, 30}}, X),
    erlang:element(1, T) + erlang:element(2, T) + erlang:element(3, T).
run() -> f({a}).
"""
        return mod, "tuples_lists", src

    else:
        # Booleans, type predicates, and edge exceptions (undef, badarg, function_clause)
        a = pick_int(rng)
        sub = rng.randrange(4)
        if sub == 0:
            b1 = rng.choice(["true", "false"])
            b2 = rng.choice(["true", "false"])
            src = f"""-module({mod}).
-export([run/0, f/2]).
-compile({{no_inline, [{{f, 2}}]}}).
f(A, B) ->
    ((A and B) or (A xor (not B))).
run() -> f({b1}, {b2}).
"""
        elif sub == 1:
            # Type predicates
            lit = rng.choice([str(a), "1.5", "ok", "true", "[]", "[1,2]", "{1,2}", "#{a => 1}", "<<1,2>>", "<<1:3>>"])
            pred = rng.choice(["is_integer", "is_float", "is_number", "is_atom", "is_boolean",
                               "is_tuple", "is_list", "is_map", "is_binary", "is_bitstring"])
            src = f"""-module({mod}).
-export([run/0, f/1]).
-compile({{no_inline, [{{f, 1}}]}}).
f(X) -> erlang:{pred}(X).
run() -> f({lit}).
"""
        elif sub == 2:
            # Function clause exception
            src = f"""-module({mod}).
-export([run/0, only_zero/1]).
-compile({{no_inline, [{{only_zero, 1}}]}}).
only_zero(0) -> ok.
run() -> only_zero({1 if a == 0 else a}).
"""
        else:
            # Undef / badarg
            if rng.randint(0, 1) == 0:
                src = f"""-module({mod}).
-export([run/0]).
run() -> {mod}:does_not_exist({a}).
"""
            else:
                src = f"""-module({mod}).
-export([run/0, f/1]).
-compile({{no_inline, [{{f, 1}}]}}).
f(X) -> erlang:hd(X).
run() -> f({a}).
"""
        return mod, "bool_pred_exc", src



# ---------------------------------------------------------------------------------------
# v1 section: entries with arguments, the send trace to a sink process, first-order stdlib
# calls (`lists`, `maps`: the runner's linkage makes them builtins answered by OTP, beamc
# links the real stdlib; map iteration order is unspecified, so keys and pairs are sorted), cross-module calls and private native records. Its own random
# stream and ids from V1_BASE, so the v0 section and its known entries never move.

V1_BASE = 100000


class A(str):
    """An atom argument."""


A_ = A


def erl_lit(v) -> str:
    if isinstance(v, A):
        return "'" + v + "'"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, list):
        return "[" + ", ".join(erl_lit(x) for x in v) + "]"
    if isinstance(v, tuple):
        return "{" + ", ".join(erl_lit(x) for x in v) + "}"
    raise TypeError(v)


def sf_lit(v) -> str:
    """`sfterm` text (scripts/specfuzz/sfterm.py) of an argument, for the Lean runner."""
    if isinstance(v, A):
        return "A" + v.encode().hex()
    if isinstance(v, int):
        return f"I{v}"
    if isinstance(v, list):
        out = "N"
        for x in reversed(v):
            out = f"L({sf_lit(x)},{out})"
        return out
    if isinstance(v, tuple):
        return "T(" + ",".join(sf_lit(x) for x in v) + ")"
    raise TypeError(v)


def pick_term(rng: random.Random, depth: int = 0):
    k = rng.randrange(5 if depth < 2 else 2)
    if k == 0:
        return pick_int(rng)
    if k == 1:
        return A(rng.choice(ATOM_POOL))
    if k == 2:
        return [pick_term(rng, depth + 1) for _ in range(rng.randrange(4))]
    if k == 3:
        return tuple(pick_term(rng, depth + 1) for _ in range(rng.randrange(1, 4)))
    return rng.randrange(-3, 6)


def gen_v1_module(i: int, rng: random.Random):
    """(entry mod, category, entry source, [(helper mod, helper source)], args after Sink)."""
    mod = f"df_v_{i:04d}"
    hlp = f"df_w_{i:04d}"
    cat = i % 8
    head = f"-module({mod}).\n-export([run/2]).\n"
    if cat == 0:
        n = rng.randrange(0, 6)
        src = head + """run(Sink, N) -> loop(Sink, N, 0, 0).
loop(_Sink, N, I, Acc) when I >= N -> Acc;
loop(Sink, N, I, Acc) ->
    Sink ! {step, I, I * I},
    loop(Sink, N, I + 1, Acc + I).
"""
        return mod, "v1_send_loop", src, [], [n]
    if cat == 1:
        src = head + """run(Sink, X) ->
    Tag = if is_integer(X) -> int;
             is_atom(X) -> atom;
             is_list(X) -> list;
             is_tuple(X) -> tuple;
             true -> other end,
    Sink ! {Tag, X},
    case X of
        [H | _] -> Sink ! {head, H}, length(X);
        {A} -> Sink ! one, A;
        {A, B} -> Sink ! two, {B, A};
        _ when is_integer(X), X > 0 -> Sink ! pos, X - 1;
        _ -> none
    end.
"""
        return mod, "v1_send_branch", src, [], [pick_term(rng)]
    if cat == 2:
        d = rng.choice([0, 0, 1, -3, 7])
        src = head + f"""run(Sink, X) ->
    Sink ! {{before, X}},
    R = try
            Sink ! trying,
            V = 100 div (X - {d}),
            Sink ! {{divided, V}},
            V
        catch
            C:E -> Sink ! {{caught, C, E}}, {{C, E}}
        end,
    Sink ! after_try,
    _ = 1 div (X - {d}),
    R.
"""
        return mod, "v1_send_try", src, [], [rng.choice([0, 1, -3, 7, 5, pick_int(rng)])]
    if cat == 3:
        l = [rng.randrange(-5, 10) for _ in range(rng.randrange(0, 6))]
        src = head + """run(Sink, L) ->
    Sink ! {rev, lists:reverse(L)},
    Sink ! {sorted, lists:sort(L), lists:usort(L)},
    Sink ! {mm, lists:member(3, L), lists:delete(3, L)},
    S = lists:sum(L),
    Sink ! {sum, S},
    {lists:nth(1, L), lists:last(L), lists:max(L), lists:min(L), S}.
"""
        return mod, "v1_stdlib_lists", src, [], [l]
    if cat == 4:
        keys = [A(rng.choice(ATOM_POOL)) for _ in range(rng.randrange(0, 5))]
        pairs = [(k, rng.randrange(0, 50)) for k in keys]
        probe = A(rng.choice(ATOM_POOL))
        src = head + f"""run(Sink, L) ->
    M = maps:from_list(L),
    Sink ! {{size, maps:size(M), lists:sort(maps:keys(M))}},
    Sink ! {{list, lists:sort(maps:to_list(M))}},
    M2 = maps:put(extra, 1, maps:remove('{probe}', M)),
    Sink ! {{found, maps:find('{probe}', M), maps:is_key('{probe}', M2)}},
    Sink ! {{merged, lists:sort(maps:to_list(maps:merge(M, M2)))}},
    {{maps:get('{probe}', M, none), maps:get('{probe}', M)}}.
"""
        return mod, "v1_stdlib_maps", src, [], [pairs]
    if cat == 5:
        n = rng.randrange(0, 6)
        k = rng.randrange(0, 7)
        src = head + f"""run(Sink, N) ->
    L = lists:seq(1, N),
    Sink ! {{seq, L, lists:seq(N, 1, -1)}},
    Z = lists:zip(L, lists:duplicate(N, x)),
    Sink ! {{zip, Z, lists:keyfind({k}, 1, Z)}},
    Sink ! {{flat, lists:flatten([L, [[N]], []]), lists:append(L, [N])}},
    Sink ! {{sub, lists:sublist(L, 2), lists:sublist(L, 2, 2)}},
    {{lists:split({k}, L), lists:keysort(2, [{{b, 2}}, {{a, 1}}, {{c, 0}}])}}.
"""
        return mod, "v1_stdlib_seq", src, [], [n]
    if cat == 6:
        src = head + f"""run(Sink, X) ->
    Sink ! {{call, X}},
    R = {hlp}:step(Sink, X),
    Sink ! {{back, R}},
    {hlp}:check(R).
"""
        hsrc = f"""-module({hlp}).
-export([step/2, check/1]).
step(Sink, X) when is_integer(X) -> Sink ! {{helper, X}}, X * 2;
step(Sink, X) -> Sink ! {{helper_other, X}}, {{wrapped, X}}.
check(R) when is_integer(R), R > 10 -> big;
check(R) when is_integer(R) -> small;
check(R) -> erlang:error({{not_int, R}}).
"""
        return mod, "v1_cross_module", src, [(hlp, hsrc)], [pick_term(rng)]
    # Private native record of another module: the local form reads it by name, the remote
    # form and an update need the record to be exported ({badrecord, R}).
    form = rng.randrange(3)
    body = ["R#hid.a", f"R#{hlp}:hid.a", f"R#{hlp}:hid{{a = 2}}"][form]
    src = head + f"""-record #hid{{a = 0}}.
run(Sink, X) ->
    R = {hlp}:mk(X),
    Sink ! made,
    try {body} of
        V -> Sink ! {{ok, V}}, V
    catch
        error:{{badrecord, _}} -> Sink ! badrecord, badrecord
    end.
"""
    hsrc = f"""-module({hlp}).
-export([mk/1]).
-record #hid{{a = 1}}.
mk(X) -> #hid{{a = X}}.
"""
    return mod, f"v1_private_record_{['local_get', 'remote_get', 'update'][form]}", src, [(hlp, hsrc)], [pick_int(rng)]


# Shapes the mutation test found missing (ids from V1_SHAPES): type tests on edge values,
# tuple destructuring, map updates of existing keys, a receive after a timed-out receive, and
# erlang:get_module_info (F0's builtin; keys every runtime agrees on: module, exports), and the
# inline BIFs the corpus never called (element, tl, byte_size, trunc).
V1_SHAPES = V1_BASE + 3000
V1_SHAPE_PROGRAMS = [
    ("typetest_edges", "Vs = [{}, [], <<>>, <<1:1>>, #{}, 0, 0.0, -0.0, '', true, fun() -> ok end, {a, b, c}, [x]],\n"
     "    R = [[?MODULE:g(T, V) || T <- [tuple, list, binary, bitstring, map, integer, float, number, atom,\n"
     "                                  boolean, function, function0, nonempty, nil, tagged]]\n"
     "         ++ [?MODULE:tsize(V)] || V <- Vs],\n"
     "    Sink ! {n, X}, R", [0]),
    ("tuple_case", "case X of {A, B, C} -> Sink ! {three, C, A}, {B, A}; "
     "{A, _, C, D} -> Sink ! four, {D, C, A}; _ -> other end", [(1, 2, 3)]),
    ("tuple_case", None, [(A_("a"), A_("b"), A_("c"), A_("d"))]),
    ("tuple_case", None, [(A_("x"),)]),
    ("tuple_match", "{P, Q, R} = X, Sink ! P, {R, Q}", [(1, 2, 3)]),
    ("tuple_match", None, [(1, 2)]),
    ("map_update", "M = #{a => 1, b => 2}, M1 = M#{a => X}, M2 = M1#{b := X}, M3 = M2#{c => X},\n"
     "    Sink ! {M1, M2, M3},\n"
     "    E = try M#{c := X} of V -> {ok, V} catch error:Err -> {caught, Err} end,\n"
     "    {map_size(M3), maps:get(a, M2), E}", [7]),
    ("map_update", None, [A_("k")]),
    ("receive_rescan", "self() ! {m, 1}, self() ! {m, 2},\n"
     "    R1 = receive {other} -> x after 5 -> t end,\n"
     "    R2 = receive {m, N} -> N after 0 -> none end,\n"
     "    R3 = receive {m, N2} -> N2 after 5 -> none end,\n"
     "    R4 = receive {m, N3} -> N3 after 0 -> none end,\n"
     "    Sink ! {X, R1}, {R2, R3, R4}", [0]),
    ("module_info", "case X of exports -> lists:sort(?MODULE:module_info(exports));\n"
     "               _ -> try ?MODULE:module_info(X) catch error:E -> {caught, E} end end", [A_("module")]),
    ("module_info", None, [A_("exports")]),
    ("module_info", None, [A_("nonsense")]),
    # element/tl/byte_size/trunc (BIFs beamc inlines) on operands the compiler cannot see
    # through, including the failing ones.
    ("inline_bifs", "T = fun(F) -> try F() catch error:Er -> {caught, Er} end end,\n"
     "    Y = ?MODULE:extra(X),\n"
     "    R = [T(fun() -> element(I, Y) end) || I <- [0, 1, 2, 4]]\n"
     "        ++ [T(fun() -> tl(Y) end), T(fun() -> byte_size(Y) end), T(fun() -> trunc(Y) end),\n"
     "            T(fun() -> trunc(Y / 4) end),\n"
     "            T(fun() -> byte_size(?MODULE:extra(<<1, 2, 3, 4, 5>>)) end),\n"
     "            T(fun() -> byte_size(?MODULE:extra(<<1:3>>)) end),\n"
     "            T(fun() -> trunc(?MODULE:extra(-2.5)) end),\n"
     "            T(fun() -> trunc(?MODULE:extra(1.0e20)) end)],\n"
     "    Sink ! {n, length(R)}, R", [(1, 2, 3)]),
    ("inline_bifs", None, [[A_("a"), A_("b")]]),
    ("inline_bifs", None, [-7]),
    ("inline_bifs", None, [A_("x")]),
]


def gen_v1_shape_cases():
    out, body = [], None
    for i, (name, b, args) in enumerate(V1_SHAPE_PROGRAMS):
        body = b if b is not None else body
        mod = f"df_t_{i:04d}"
        src = f"""-module({mod}).
-export([run/2, extra/1, g/2, tsize/1]).
run(Sink, X) ->
    {body}.
extra(Y) -> Y.
tsize(V) when is_tuple(V) -> tuple_size(V);
tsize(_) -> none.
%% Guard type tests (the test instructions, not the BIFs: a clause answering true/false
%% would compile to the BIF).
g(tuple, V) when is_tuple(V) -> yes;
g(list, V) when is_list(V) -> yes;
g(binary, V) when is_binary(V) -> yes;
g(bitstring, V) when is_bitstring(V) -> yes;
g(map, V) when is_map(V) -> yes;
g(integer, V) when is_integer(V) -> yes;
g(float, V) when is_float(V) -> yes;
g(number, V) when is_number(V) -> yes;
g(atom, V) when is_atom(V) -> yes;
g(boolean, V) when is_boolean(V) -> yes;
g(function, V) when is_function(V) -> yes;
g(function0, V) when is_function(V, 0) -> yes;
g(nonempty, [_ | _]) -> yes;
g(nil, []) -> yes;
g(tagged, {{a, _, _}}) -> yes;
g(_, _) -> no.
"""
        out.append((V1_SHAPES + i, mod, f"v1_shape_{name}", src, [], args))
    return out


# Native records across two modules: module A exports `pt` and keeps `hid` private; the
# entry module creates, reads and updates them with the remote forms. Fixed programs (ids
# from V1_RECORDS), each with two arguments.
V1_RECORDS = V1_BASE + 1000
V1_RECORD_FORMS = [
    ("create_exported", "R = #{a}:pt{{x = X}}, Sink ! {{made, R}}, R"),
    ("create_private", "R = #{a}:hid{{a = X}}, Sink ! {{made, R}}, R"),
    ("get_exported", "R = {a}:mk(X), Sink ! {{made, R}}, {{R#{a}:pt.x, R#{a}:pt.y}}"),
    ("get_private", "R = {a}:mkh(X), Sink ! {{made, R}}, R#{a}:hid.a"),
    ("update_exported", "R = {a}:mk(X), Sink ! {{made, R}}, R#{a}:pt{{y = X}}"),
]


def gen_v1_record_cases():
    out = []
    for j, (name, body) in enumerate(V1_RECORD_FORMS):
        for k, arg in enumerate([7, A("w")]):
            i = j * 2 + k
            mod, hlp = f"df_r_{i:04d}", f"df_s_{i:04d}"
            src = f"""-module({mod}).
-export([run/2]).
run(Sink, X) ->
    try
        {body.format(a=hlp)}
    catch
        error:E -> Sink ! {{caught, E}}, {{caught, E}}
    end.
"""
            hsrc = f"""-module({hlp}).
-export([mk/1, mkh/1]).
-export_record([pt]).
-record #pt{{x = 0, y = 0}}.
-record #hid{{a}}.
mk(X) -> #pt{{x = X}}.
mkh(X) -> #hid{{a = X}}.
"""
            out.append((V1_RECORDS + i, mod, f"v1_records2_{name}", src, [(hlp, hsrc)], [arg]))
    return out


# Receive shapes (ids from V1_RECEIVE): each shape with 0, 1 or 3 messages sent to self
# first; afterwards the mailbox is drained with `after 0` and sent to the sink, so what a
# receive leaves in the queue is compared too. Messages that come during the wait: V1_LATE.
V1_RECEIVE = V1_BASE + 2000
V1_RECEIVE_SHAPES = [
    # (name, receive expression; `Msgs` are the messages sent first)
    ("noclause_after0", "receive after 0 -> timeout end"),
    ("noclause_after5", "receive after 5 -> timeout end"),
    ("hit_after0", "receive {m, N} -> {got, N} after 0 -> timeout end"),
    ("hit_after5", "receive {m, N} -> {got, N} after 5 -> timeout end"),
    ("miss_after0", "receive {other, N} -> {got, N} after 0 -> timeout end"),
    ("miss_after5", "receive {other, N} -> {got, N} after 5 -> timeout end"),
    ("hit_infinity", "receive {m, N} -> {got, N} end"),
    ("selective_last", "receive {m, 3} -> got3; {m, 9} -> got9 after 0 -> timeout end"),
    ("guard", "receive {m, N} when N > 1 -> {big, N} after 0 -> timeout end"),
    ("nested", "receive {m, A} -> receive {m, B} -> {both, A, B} after 0 -> {one, A} end "
               "after 0 -> none end"),
    ("after_var", "begin T = Msgs rem 2, receive {other, N} -> {got, N} after T -> timeout end end"),
    ("after_var_infinity", "begin T = case Msgs of 0 -> 0; _ -> infinity end, "
                           "receive {m, N} -> {got, N} after T -> timeout end end"),
    ("loop", "loop_recv(0)"),
]


def gen_v1_receive_cases():
    out = []
    for j, (name, expr) in enumerate(V1_RECEIVE_SHAPES):
        for k, n in enumerate([0, 1, 3]):
            if name == "hit_infinity" and n == 0:
                continue  # would block forever on every implementation
            i = j * 3 + k
            mod = f"df_q_{i:04d}"
            src = f"""-module({mod}).
-export([run/2]).
run(Sink, Msgs) ->
    [self() ! {{m, M}} || M <- lists:seq(1, Msgs)],
    R = {expr},
    Sink ! {{result, R}},
    Sink ! {{left, drain([])}},
    R.
drain(Acc) ->
    receive M -> drain([M | Acc]) after 0 -> rev(Acc, []) end.
loop_recv(Acc) ->
    receive {{m, N}} -> loop_recv(Acc + N) after 0 -> Acc end.
rev([], Acc) -> Acc;
rev([H | T], Acc) -> rev(T, [H | Acc]).
"""
            out.append((V1_RECEIVE + i, mod, f"v1_receive_{name}", src, [], [n]))
    return out

# Receives whose message comes only while they wait (ids from V1_LATE): `erlang:send_after/3` to the process itself, so
# the first look finds nothing. The mailbox is drained and reported as above. A timeout and a message that would end the
# same receive are seconds apart; elsewhere both orders give the same result.
V1_LATE = V1_BASE + 6000
V1_LATE_SHAPES = [
    # (name, [(milliseconds, message)], body that binds R)
    ("infinity", [(20, "{m, {X, <<\"late\">>, [a]}}")], "R = receive {m, N} -> {got, N} end"),
    ("before_timeout", [(20, "{m, X}")], "R = receive {m, N} -> {got, N} after 5000 -> timeout end"),
    ("before_timeout_var", [(20, "{m, X}")], "T = X * 1000, R = receive {m, N} -> {got, N} after T -> timeout end"),
    ("second_one", [(20, "{x, X}"), (120, "{m, X}")], "R = receive {m, N} -> {got, N} after 5000 -> timeout end"),
    ("behind_others", [(20, "{m, X}")],
     "self() ! {x, 1}, self() ! {x, 2}, R = receive {m, N} -> {got, N} after 5000 -> timeout end"),
    ("guard", [(20, "{m, 1}"), (120, "{m, X}")], "R = receive {m, N} when N > 1 -> {got, N} end"),
    ("out_of_order", [(20, "{m, 1}"), (120, "{m, 2}")],
     "R1 = receive {m, 2} -> second after 5000 -> timeout end, R2 = receive {m, N} -> N after 0 -> none end, R = {R1, R2}"),
    ("one_each", [(20, "{m, 1}"), (120, "{m, X}")],
     "R1 = receive {m, A} -> A end, R2 = receive {m, B} -> B after 5000 -> timeout end, R = {R1, R2}"),
    ("marker", [], "self() ! {x, X}, Ref = make_ref(), erlang:send_after(20, self(), {Ref, X}),\n"
     "    R = receive {Ref, N} -> {got, N} after 5000 -> timeout end"),
    ("not_taken", [(20, "{x, X}")], "R = receive {m, N} -> {got, N} after 1000 -> timeout end"),
    ("no_clause", [(20, "{x, X}")], "R = receive after 1000 -> timeout end"),
    ("after_timeout", [(300, "{m, X}")],
     "R1 = receive {other, A} -> {got, A} after 5 -> timeout end, R2 = receive {m, B} -> {got, B} end, R = {R1, R2}"),
]


def gen_v1_late_cases():
    out = []
    for i, (name, later, body) in enumerate(V1_LATE_SHAPES):
        mod = f"df_l_{i:04d}"
        sends = "".join(f"    erlang:send_after({ms}, self(), {msg}),\n" for ms, msg in later)
        src = f"""-module({mod}).
-export([run/2]).
run(Sink, X) ->
{sends}    {body},
    Sink ! {{result, R}},
    Sink ! {{left, drain([])}},
    R.
drain(Acc) ->
    receive M -> drain([M | Acc]) after 0 -> rev(Acc, []) end.
rev([], Acc) -> Acc;
rev([H | T], Acc) -> rev(T, [H | Acc]).
"""
        out.append((V1_LATE + i, mod, f"v1_late_{name}", src, [], [7]))
    return out


# Hand-written BEAM assembly (`erlc +from_asm`): shapes erlc does not emit but that pass
# beam_validator and run on OTP, so they are inside the top-level theorem (it quantifies over
# any module `compile_program` accepts, not over erlc's output). Helper modules whose name is
# in ASM_MODS are written as `<mod>.S` and compiled with `from_asm`.
V1_ASM = V1_BASE + 4000
ASM_MODS: set = set()

# `test_heap` between the handler label and `try_case` (erlc always puts it after
# `try_case`). Measured over OTP 29.1.2's 1321 modules (4671 handlers) and 11 option sets:
# never emitted. Moving it before `try_case` without keeping the one after is rejected by
# beam_validator, so only this form is here.
ASM_TRY_HEAP_BEFORE_TRY_CASE = """{{module, {m}}}.
{{exports, [{{a,1}},{{module_info,0}},{{module_info,1}}]}}.
{{attributes, []}}.
{{labels, 8}}.

{{function, a, 1, 2}}.
  {{label,1}}.
    {{func_info,{{atom,{m}}},{{atom,a}},1}}.
  {{label,2}}.
    {{allocate,2,1}}.
    {{move,{{x,0}},{{y,0}}}}.
    {{'try',{{y,1}},{{f,3}}}}.
    {{call_fun,0}}.
    {{try_end,{{y,1}}}}.
    {{deallocate,2}}.
    return.
  {{label,3}}.
    {{test_heap,6,0}}.
    {{try_case,{{y,1}}}}.
    {{test_heap,6,3}}.
    {{put_list,{{y,0}},nil,{{x,2}}}}.
    {{put_tuple2,{{x,0}},{{list,[{{x,0}},{{x,1}},{{x,2}}]}}}}.
    {{deallocate,2}}.
    return.

{{function, module_info, 0, 5}}.
  {{label,4}}.
    {{func_info,{{atom,{m}}},{{atom,module_info}},0}}.
  {{label,5}}.
    {{move,{{atom,{m}}},{{x,0}}}}.
    {{call_ext_only,1,{{extfunc,erlang,get_module_info,1}}}}.

{{function, module_info, 1, 7}}.
  {{label,6}}.
    {{func_info,{{atom,{m}}},{{atom,module_info}},1}}.
  {{label,7}}.
    {{move,{{x,0}},{{x,1}}}}.
    {{move,{{atom,{m}}},{{x,0}}}}.
    {{call_ext_only,2,{{extfunc,erlang,get_module_info,2}}}}.
"""

V1_ASM_PROGRAMS = [
    # (name, asm template, entry body calling `{h}:a/1`, arguments)
    ("try_heap_before_try_case", ASM_TRY_HEAP_BEFORE_TRY_CASE,
     "F = case K of error -> fun() -> error(boom) end; throw -> fun() -> throw(x) end; "
     "exit -> fun() -> exit(y) end; _ -> fun() -> ok end end, R = {h}:a(F), "
     "Sink ! {{result, R}}, R", k)
    for k in ("error", "throw", "exit", "ok")
]


def gen_v1_asm_cases():
    out = []
    for i, (name, tmpl, body, k) in enumerate(V1_ASM_PROGRAMS):
        mod, h = f"df_x_{i:04d}", f"df_x_{i:04d}_asm"
        ASM_MODS.add(h)
        src = f"""-module({mod}).
-export([run/2]).
run(Sink, K) ->
    {body.format(h=h)}.
"""
        out.append((V1_ASM + i, mod, f"v1_asm_{name}", src, [(h, tmpl.format(m=h))], [A(k)]))
    return out

DISPATCH_HELPER_ERL = r"""
hex_nibble(N) when N < 10 -> $0 + N;
hex_nibble(N) -> $a + (N - 10).

hex_bytes(<<>>, Acc) -> lists:reverse(Acc);
hex_bytes(<<B:8, Rest/binary>>, Acc) ->
    hex_bytes(Rest, [hex_nibble(B band 15), hex_nibble(B bsr 4) | Acc]).

pad_bits(Bin) ->
    Rem = erlang:bit_size(Bin) rem 8,
    case Rem of
        0 -> Bin;
        _ -> Pad = 8 - Rem, <<Bin/bitstring, 0:Pad>>
    end.

canon(V) when is_integer(V) ->
    "I:" ++ erlang:integer_to_list(V);
canon(V) when is_record(V) ->
    Fs = [hex_bytes(erlang:atom_to_binary(F, utf8), []) ++ ":" ++ canon(records:get(F, V))
          || F <- records:get_field_names(V)],
    "REC(" ++ hex_bytes(erlang:atom_to_binary(records:get_module(V), utf8), []) ++ "," ++
        hex_bytes(erlang:atom_to_binary(records:get_name(V), utf8), []) ++ "," ++
        join_comma(Fs) ++ ")";
canon(V) when is_float(V) ->
    "F:" ++ hex_bytes(<<V:64/float-big>>, []);
canon(V) when is_atom(V) ->
    "A:" ++ hex_bytes(erlang:atom_to_binary(V, utf8), []);
canon([]) ->
    "[]";
canon([H | T]) ->
    "C(" ++ canon(H) ++ "," ++ canon(T) ++ ")";
canon(V) when is_tuple(V) ->
    "T(" ++ join_comma(canon_tuple(1, erlang:tuple_size(V), V)) ++ ")";
canon(V) when is_bitstring(V) ->
    "B(" ++ erlang:integer_to_list(erlang:bit_size(V)) ++ ":" ++ hex_bytes(pad_bits(V), []) ++ ")";
canon(V) when is_map(V) ->
    Pairs = [canon(K) ++ "=>" ++ canon(Val) || {K, Val} <- maps_to_list(V)],
    "M(" ++ join_comma(sort_strs(Pairs)) ++ ")";
canon(V) when is_function(V) ->
    "FN";
canon(V) when is_pid(V) ->
    "PID";
canon(V) when is_port(V) ->
    "PORT";
canon(V) when is_reference(V) ->
    "REF".

canon_tuple(I, N, _T) when I > N -> [];
canon_tuple(I, N, T) -> [canon(erlang:element(I, T)) | canon_tuple(I + 1, N, T)].

join_comma([]) -> "";
join_comma([X]) -> X;
join_comma([X | Xs]) -> X ++ "," ++ join_comma(Xs).

sort_strs([]) -> [];
sort_strs([P | Rest]) ->
    sort_strs([X || X <- Rest, X < P]) ++ [P] ++ sort_strs([X || X <- Rest, X >= P]).

maps_to_list(M) ->
    Iter = maps:iterator(M),
    maps_iter_collect(maps:next(Iter), []).

maps_iter_collect(none, Acc) -> Acc;
maps_iter_collect({K, V, Next}, Acc) ->
    maps_iter_collect(maps:next(Next), [{K, V} | Acc]).

drain_mailbox() ->
    receive
        _ -> drain_mailbox()
    after 0 ->
        ok
    end.

norm_reason({badarity, {F, Args}}) when is_function(F) ->
    {badarity, {fn_placeholder, Args}};
norm_reason({'EXIT', {Reason, _Stack}}) ->
    {'EXIT', {Reason, []}};
norm_reason(R) ->
    R.

%% v1: the entry gets a sink process; the result is {Result, Sends}.
run_two(Id, Call) ->
    drain_mailbox(),
    Sink = spawn(fun() -> sink([]) end),
    Res =
        try Call(Sink) of
            V -> {ret, Id, canon({V, sink_dump(Sink)})}
        catch
            C:R -> {exc, Id, C, canon({norm_reason(R), sink_dump(Sink)})}
        end,
    drain_mailbox(),
    erlang:display(Res).

sink(Acc) ->
    receive
        {'$sf_dump', From} -> From ! {'$sf_sends', rev(Acc, [])};
        M -> sink([M | Acc])
    end.

sink_dump(Sink) ->
    Sink ! {'$sf_dump', self()},
    receive {'$sf_sends', L} -> L end.

rev([], Acc) -> Acc;
rev([H | T], Acc) -> rev(T, [H | Acc]).

run_one(Id, Mod) ->
    drain_mailbox(),
    Res =
        try Mod:run() of
            V -> {ret, Id, canon(V)}
        catch
            C:R -> {exc, Id, C, canon(norm_reason(R))}
        end,
    drain_mailbox(),
    erlang:display(Res).
"""


def dispatch_call(idx, mod) -> str:
    v1 = V1_ARGS.get(idx)
    if v1 is None:
        return f"    run_one({idx}, {mod}),"
    args = "".join(", " + erl_lit(a) for a in v1)
    # OTP loads modules on first call, and remote native record creation needs the defining
    # module loaded: load the program's modules first, as a closed-world program has them.
    load = "".join(f"_ = code:ensure_loaded({m}), " for m in [mod] + V1_HELPERS.get(idx, []))
    return f"    {load}run_two({idx}, fun(Sink) -> {mod}:run(Sink{args}) end),"


# Arguments (after the sink) of the v1 entries, by id; their helper modules.
V1_ARGS: dict = {}
V1_HELPERS: dict = {}


def build_dispatch_erl(batch_mod: str, items: list) -> str:
    calls = "\n".join(dispatch_call(idx, mod) for idx, mod in items)
    return f"""-module({batch_mod}).
-export([main/0]).
{DISPATCH_HELPER_ERL}
main() ->
{calls}
    ok.
"""


def parse_display_line(line: str):
    """Parse `{ret,Id,"..."}` or `{exc,Id,cls,"..."}` printed by erlang:display/1."""
    s = line.strip()
    if s.startswith("{ret,"):
        rest = s[5:-1]  # Id,"..."
        comma = rest.find(",")
        idx = int(rest[:comma])
        val = rest[comma + 1:]
        if val.startswith('"') and val.endswith('"'):
            val = val[1:-1]
        return idx, ("RET", val)
    elif s.startswith("{exc,"):
        rest = s[5:-1]  # Id,cls,"..."
        c1 = rest.find(",")
        idx = int(rest[:c1])
        rest2 = rest[c1 + 1:]
        c2 = rest2.find(",")
        cls = rest2[:c2]
        reason = rest2[c2 + 1:]
        if reason.startswith('"') and reason.endswith('"'):
            reason = reason[1:-1]
        return idx, ("EXC", cls, reason)
    return None


def norm_lean_outcome(parts: list):
    tag = parts[0]
    if tag == "RET":
        return ("RET", parts[2])
    elif tag == "EXC":
        cls = parts[2]
        reason = parts[3]
        # Normalize old-catch {'EXIT', {R, []}} which already prints as T(A:45584954,T(...,[]))
        return ("EXC", cls, reason)
    return (tag, parts[2] if len(parts) > 2 else "")


def norm_term_for_compare(outcome):
    """Normalize synthetic stacktrace or fun placeholder differences in exception reasons."""
    if outcome[0] == "RET":
        val = outcome[1]
        # Normalize {'EXIT', {Reason, Stack}} returned by old-style `catch`
        # Hex of "EXIT" is 45584954.
        if val.startswith("T(A:45584954,T(") and val.endswith("))"):
            # Keep only the Reason, drop stacktrace differences (Lean FullBeamSpec uses [])
            inner = val[len("T(A:45584954,T("):-2]
            # Strip trailing ,C(...) or ,[]
            # Simple balanced split for 2-element tuple
            depth = 0
            split_at = -1
            for i, ch in enumerate(inner):
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                elif ch == "," and depth == 0:
                    split_at = i
                    break
            if split_at >= 0:
                return ("RET", f"T(A:45584954,T({inner[:split_at]},[]))")
        return outcome
    return outcome


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--count", type=int, default=1000)
    ap.add_argument("--seed", type=int, default=20261201)
    ap.add_argument("--v1-count", type=int, default=0,
                    help="also generate this many v1 programs (ids from 100000): entries with "
                         "arguments, sink send traces, stdlib calls, cross-module calls")
    ap.add_argument("--batch-size", type=int, default=50)
    ap.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 4))
    ap.add_argument("--otp-bin", type=Path, required=True)
    ap.add_argument("--beamc-bin", type=Path, required=True)
    ap.add_argument("--beamrt-lib", type=Path, required=True)
    ap.add_argument("--helper-bin", type=Path, default=None, help="unused (the runner decodes modules)")
    ap.add_argument("--lean-runner", type=Path, default=None,
                    help="beam_diff_runner executable (not needed with --lean-out)")
    ap.add_argument("--json-out", type=Path, default=None)
    ap.add_argument("--known", type=Path, action="append", default=None,
                    help="TSV of accepted mismatches (id, OTP, Lean, beamc, label) for this seed and "
                         "count: exit 1 only on other mismatches, changed results or fixed entries. "
                         "Repeatable (a --v1-count run takes known_module.tsv for the v0 section and "
                         "known_module_v1.tsv for the rest); the '#SF' line whose v1= matches the run "
                         "gives the executed/skipped counts")
    ap.add_argument("--write-known", type=Path, default=None,
                    help="write the current 3-way mismatches as such a TSV (label column: -)")
    ap.add_argument("--dump-decoded", type=Path, default=None,
                    help="also write the decoded module stream (input of the Lean runner) here")
    ap.add_argument("--lean-out", type=Path, default=None,
                    help="read the Lean runner output from this file instead of running it "
                         "(the runner ran elsewhere on the --dump-decoded stream)")
    args = ap.parse_args()

    t0 = time.time()
    rng = random.Random(args.seed)
    env = dict(os.environ)
    env["PATH"] = str(args.otp_bin) + ":" + env["PATH"]

    with tempfile.TemporaryDirectory(prefix="beamc_diff_beam_") as tmpdir:
        tmp = Path(tmpdir)
        modules = []  # list of (idx, mod_name, cat, erl_src)
        cat_counts = collections.Counter()

        # Generate enough modules so we have >= args.count total compiled .beam modules
        for idx in range(args.count):
            mod, cat, src = gen_module(idx, rng, include_probes=True)
            (tmp / f"{mod}.erl").write_text(src)
            modules.append((idx, mod, cat, src))
            cat_counts[cat] += 1
        v1_rng = random.Random(args.seed + 1)
        for i in range(args.v1_count):
            idx = V1_BASE + i
            mod, cat, src, helpers, v1args = gen_v1_module(i, v1_rng)
            (tmp / f"{mod}.erl").write_text(src)
            for hmod, hsrc in helpers:
                (tmp / f"{hmod}.erl").write_text(hsrc)
            V1_ARGS[idx] = v1args
            V1_HELPERS[idx] = [h for h, _ in helpers]
            modules.append((idx, mod, cat, src))
            cat_counts[cat] += 1
        for idx, mod, cat, src, helpers, v1args in (
                gen_v1_record_cases() + gen_v1_receive_cases() + gen_v1_shape_cases()
                + gen_v1_asm_cases() + gen_v1_late_cases() if args.v1_count else []):
            (tmp / f"{mod}.erl").write_text(src)
            for hmod, hsrc in helpers:
                (tmp / f"{hmod}.{'S' if hmod in ASM_MODS else 'erl'}").write_text(hsrc)
            V1_ARGS[idx] = v1args
            V1_HELPERS[idx] = [h for h, _ in helpers]
            modules.append((idx, mod, cat, src))
            cat_counts[cat] += 1

        # Build batch dispatchers for erl & beamc
        batches = []
        for b_idx in range(0, len(modules), args.batch_size):
            chunk = modules[b_idx:b_idx + args.batch_size]
            b_mod = f"df_dispatch_{b_idx // args.batch_size:03d}"
            items = [(idx, mod) for idx, mod, _, _ in chunk]
            (tmp / f"{b_mod}.erl").write_text(build_dispatch_erl(b_mod, items))
            batches.append((b_mod, chunk))

        # 1. Compile ALL .erl files inside ONE OTP 29.1.2 VM (parallel across workers!)
        t_comp0 = time.time()
        all_erls = ([f"{mod}.erl" for _, mod, _, _ in modules] + [f"{bm}.erl" for bm, _ in batches]
                    + [f"{h}.{'S' if h in ASM_MODS else 'erl'}" for hs in V1_HELPERS.values() for h in hs])
        list_file = tmp / "compile_list.txt"
        list_file.write_text("\n".join(str(tmp / f) for f in all_erls) + "\n")
        compile_eval = (
            f'{{ok, Bin}} = file:read_file("{list_file}"), '
            f'Files = [binary_to_list(L) || L <- binary:split(Bin, <<"\\n">>, [global, trim_all])], '
            f'Parent = self(), '
            f'Pids = [spawn_link(fun() -> '
            f'  Asm = [from_asm || filename:extension(F) =:= ".S"], '
            f'  Res = compile:file(F, Asm ++ [deterministic, no_line_info, {{outdir, "{tmp}"}}]), '
            f'  Parent ! {{done, F, Res}} end) || F <- Files], '
            f'Errs = [R || _ <- Pids, R <- [receive {{done, F, {{ok, _}}}} -> ok; {{done, F, E}} -> {{err, F, E}} end], R =/= ok], '
            f'case Errs of [] -> io:format("COMPILED_OK ~p~n", [length(Files)]); _ -> io:format("COMPILE_ERR ~p~n", [lists:sublist(Errs, 5)]), halt(1) end, '
            f'halt().'
        )
        comp_out = subprocess.check_output(
            [str(args.otp_bin / "erl"), "-noshell", "-eval", compile_eval],
            env=env, text=True, stderr=subprocess.STDOUT,
        )
        if "COMPILED_OK" not in comp_out:
            print("OTP compile failed:", comp_out, file=sys.stderr)
            sys.exit(1)
        t_comp = time.time() - t_comp0

        # 2. Engine 1: Run all batches on real OTP 29.1.2 `erl` (`beam.smp`)
        t_erl0 = time.time()
        erl_eval = (
            ",".join(f"{bm}:main()" for bm, _ in batches) + ", halt()."
        )
        erl_out = subprocess.check_output(
            [str(args.otp_bin / "erl"), "-pa", str(tmp), "-noshell", "-eval", erl_eval],
            env=env, text=True, stderr=subprocess.DEVNULL,
        )
        erl_results = {}
        for line in erl_out.splitlines():
            parsed = parse_display_line(line)
            if parsed is not None:
                erl_results[parsed[0]] = parsed[1]
        t_erl = time.time() - t_erl0

        # 3. Engine 2: Run all .beam files through `beamc-fuzz-helper decode-beam` -> `beam_diff_runner`
        t_lean0 = time.time()
        # The runner decodes the raw module bytes itself with the extracted decode_module,
        # as the top-level theorem's `SourceOfModules` does.
        def raw_line(idx, mod):
            # v1: the entry module first, then its helpers; `P` is the sink pid.
            beams = ",".join((tmp / f"{m}.beam").read_bytes().hex()
                             for m in [mod] + V1_HELPERS.get(idx, []))
            extra = "".join(" " + a for a in
                            (["P"] + [sf_lit(v) for v in V1_ARGS[idx]] if idx in V1_ARGS else []))
            return f"RAW {idx} {'run'.encode().hex()} {beams}{extra}\n"
        decoded_stream = "".join(raw_line(idx, mod) for idx, mod, _, _ in modules)
        import hashlib
        v1_tag = f" v1={args.v1_count}" if args.v1_count else ""
        stream_header = (f"#SF diff_beam seed={args.seed} count={args.count}{v1_tag} "
                         f"sha256={hashlib.sha256(decoded_stream.encode()).hexdigest()}")
        if args.dump_decoded:
            args.dump_decoded.write_text(stream_header + "\n" + decoded_stream)
        if args.lean_out:
            lean_out = args.lean_out.read_text()
            # The runner echoes the stream header: the output must belong to this very
            # stream (same seed, count and decoded modules).
            if stream_header not in lean_out.splitlines():
                sys.exit(f"--lean-out was not produced from this decoded stream ({stream_header})")
        elif args.lean_runner is None:
            # scripts/refsem-check.sh runs a --dump-decoded pass with neither option and takes
            # this exact message (after the dump) as that pass's success: keep the wording
            sys.exit("--lean-runner or --lean-out is required")
        else:
            lean_out = subprocess.check_output(
                [str(args.lean_runner)], input=decoded_stream, text=True
            )
        lean_results = {}
        lean_skips = collections.Counter()
        skip_opcode_hist = collections.Counter()
        exec_opcode_hist = collections.Counter()
        decode_errors = []

        for line in lean_out.splitlines():
            p = line.split()
            if not p:
                continue
            tag = p[0]
            if tag == "DECODE_ERR":
                idx = int(p[1])
                decode_errors.append((idx, " ".join(p[2:])))
                lean_results[idx] = ("DECODE_ERR", " ".join(p[2:]))
            elif tag == "SKIP":
                idx = int(p[1])
                reason = p[2]
                lean_skips[reason] += 1
                if reason.startswith("unsupported_opcodes:"):
                    for op_s in reason.split(":", 1)[1].split(","):
                        if op_s:
                            op_n = int(op_s)
                            skip_opcode_hist[f"{op_n}:{OPCODE_NAMES.get(op_n, 'op' + op_s)}"] += 1
                lean_results[idx] = ("SKIP", reason)
            elif tag in ("RET", "EXC"):
                idx = int(p[1])
                ops_csv = p[-1]
                for op_s in ops_csv.split(","):
                    if op_s.isdigit():
                        op_n = int(op_s)
                        exec_opcode_hist[f"{op_n}:{OPCODE_NAMES.get(op_n, 'op' + op_s)}"] += 1
                lean_results[idx] = norm_lean_outcome(p)
            else:
                if len(p) >= 2 and p[1].isdigit():
                    lean_results[int(p[1])] = (tag, " ".join(p[2:]))
        t_lean = time.time() - t_lean0

        # 4. Engine 3: Compile & run batches with native `beamc` + `libbeamrt.a` in parallel!
        t_beamc0 = time.time()

        stdlib_beams = None

        def beamc_cmd(bm, chunk, exe):
            """beamc links the batch; v1 programs also get their helpers and OTP's stdlib."""
            nonlocal stdlib_beams
            beams = [str(tmp / f"{bm}.beam")] + [str(tmp / f"{mod}.beam") for _, mod, _, _ in chunk]
            flags = []
            if any(idx in V1_ARGS for idx, _, _, _ in chunk):
                beams += [str(tmp / f"{h}.beam") for idx, _, _, _ in chunk for h in V1_HELPERS.get(idx, [])]
                if stdlib_beams is None:
                    lib = subprocess.check_output(
                        [str(args.otp_bin / "erl"), "-noshell", "-eval",
                         'io:format("~s~n", [code:lib_dir(stdlib)]), halt().'], env=env, text=True)
                    # The last line: a VM may print warnings (e.g. a missing libsctp) first.
                    lib = lib.strip().splitlines()[-1].strip()
                    stdlib_beams = sorted(str(b) for b in Path(lib, "ebin").glob("*.beam"))
                    if not stdlib_beams:
                        sys.exit(f"no stdlib .beam files under {lib}/ebin")
                beams += stdlib_beams
                flags = ["--tree-shake"]
            return [str(args.beamc_bin), "--emit", "exe", *flags, "--entry", f"{bm}:main/0",
                    "--runtime", str(args.beamrt_lib), "-o", str(exe)] + beams

        def compile_and_run_chunk(bm_tag, chunk_list):
            if not chunk_list:
                return ({}, [])
            bm_src = build_dispatch_erl(bm_tag, [(idx, mod) for idx, mod, _, _ in chunk_list])
            bm_erl = tmp / f"{bm_tag}.erl"
            bm_erl.write_text(bm_src)
            cproc = subprocess.run(
                [str(args.otp_bin / "erlc"), "-o", str(tmp), str(bm_erl)],
                capture_output=True, text=True, env=env,
            )
            if cproc.returncode != 0:
                return ({}, [{"batch": bm_tag, "status": "ERLC_FAIL", "error": cproc.stderr[:300]}])
            exe = tmp / f"{bm_tag}_exe"
            cmd = beamc_cmd(bm_tag, chunk_list, exe)
            proc = subprocess.run(cmd, capture_output=True, text=True)
            if proc.returncode != 0:
                return ({}, [{"batch": bm_tag, "status": "COMPILE_FAIL", "error": (proc.stderr + proc.stdout)[:400]}])
            run_proc = subprocess.run([str(exe)], capture_output=True, text=True, timeout=30)
            res = {}
            for line in run_proc.stdout.splitlines():
                parsed = parse_display_line(line)
                if parsed is not None:
                    res[parsed[0]] = parsed[1]
            if run_proc.returncode == 0:
                return (res, [])
            # Isolate the exact crashing module (first index in chunk_list not in res) and continue with the rest!
            errs = []
            crash_pos = None
            for pos, (idx, mod, _, _) in enumerate(chunk_list):
                if idx not in res:
                    crash_pos = pos
                    res[idx] = ("CRASH", f"exit={run_proc.returncode}")
                    errs.append({"batch": bm_tag, "mod": mod, "id": idx, "status": f"CRASH(exit={run_proc.returncode})", "error": run_proc.stderr[:300]})
                    break
            if crash_pos is not None and crash_pos + 1 < len(chunk_list):
                rest_res, rest_errs = compile_and_run_chunk(f"{bm_tag}_r{crash_pos + 1}", chunk_list[crash_pos + 1:])
                res.update(rest_res)
                errs.extend(rest_errs)
            return (res, errs)

        def run_beamc_batch(batch_info):
            bm, chunk = batch_info
            exe = tmp / f"{bm}_exe"
            cmd = beamc_cmd(bm, chunk, exe)
            proc = subprocess.run(cmd, capture_output=True, text=True)
            if proc.returncode != 0:
                return ([{"batch": bm, "status": "COMPILE_FAIL", "error": (proc.stderr + proc.stdout)[:400]}], {})
            run_proc = subprocess.run([str(exe)], capture_output=True, text=True, timeout=30)
            res = {}
            for line in run_proc.stdout.splitlines():
                parsed = parse_display_line(line)
                if parsed is not None:
                    res[parsed[0]] = parsed[1]
            if run_proc.returncode == 0:
                return ([], res)
            errs = []
            crash_pos = None
            for pos, (idx, mod, _, _) in enumerate(chunk):
                if idx not in res:
                    crash_pos = pos
                    res[idx] = ("CRASH", f"exit={run_proc.returncode}")
                    errs.append({"batch": bm, "mod": mod, "id": idx, "status": f"CRASH(exit={run_proc.returncode})", "error": run_proc.stderr[:300]})
                    break
            if crash_pos is not None and crash_pos + 1 < len(chunk):
                rest_res, rest_errs = compile_and_run_chunk(f"{bm}_r{crash_pos + 1}", chunk[crash_pos + 1:])
                res.update(rest_res)
                errs.extend(rest_errs)
            return (errs, res)

        beamc_results = {}
        beamc_batch_errors = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
            for errs, res in ex.map(run_beamc_batch, batches):
                beamc_results.update(res)
                beamc_batch_errors.extend(errs)
        t_beamc = time.time() - t_beamc0

        # 5. 3-Way Comparison!
        three_way_executed = 0
        three_way_matched = 0
        three_way_mismatches = []
        two_way_skipped_by_bridge = 0
        skipped_ids = []
        two_way_matched = 0
        two_way_mismatches = []
        lean_stuck_or_other = 0

        for idx, mod, cat, src in modules:
            e_res = erl_results.get(idx)
            b_res = beamc_results.get(idx)
            l_res = lean_results.get(idx)

            if l_res is None:
                lean_stuck_or_other += 1
                three_way_mismatches.append({
                    "id": idx, "mod": mod, "cat": cat, "reason": "lean_missing",
                    "erl": e_res, "beamc": b_res, "src": src,
                })
                continue

            if l_res[0] == "SKIP":
                two_way_skipped_by_bridge += 1
                skipped_ids.append(idx)
                if e_res is not None and b_res is not None and norm_term_for_compare(e_res) == norm_term_for_compare(b_res):
                    two_way_matched += 1
                else:
                    two_way_mismatches.append({
                        "id": idx, "mod": mod, "cat": cat,
                        "skip_reason": l_res[1],
                        "erl": e_res, "beamc": b_res, "src": src,
                    })
                continue

            three_way_executed += 1
            if l_res[0] not in ("RET", "EXC"):
                lean_stuck_or_other += 1
                three_way_mismatches.append({
                    "id": idx, "mod": mod, "cat": cat,
                    "erl": e_res, "lean": l_res, "beamc": b_res, "src": src,
                })
                continue

            ne = norm_term_for_compare(e_res) if e_res else None
            nl = norm_term_for_compare(l_res)
            nb = norm_term_for_compare(b_res) if b_res else None

            if ne == nl == nb:
                three_way_matched += 1
            else:
                three_way_mismatches.append({
                    "id": idx, "mod": mod, "cat": cat,
                    "erl": ne, "lean": nl, "beamc": nb, "src": src,
                })

        elapsed = time.time() - t0
        report = {
            "total_compiled_beams": len(modules),
            "three_way_executed": three_way_executed,
            "three_way_matched": three_way_matched,
            "three_way_mismatch_count": len(three_way_mismatches),
            "bridge_skipped": two_way_skipped_by_bridge,
            "bridge_skipped_otp_beamc_matched": two_way_matched,
            "bridge_skipped_otp_beamc_mismatches": len(two_way_mismatches),
            "lean_stuck_or_other": lean_stuck_or_other,
            "decode_errors": len(decode_errors),
            "beamc_batch_errors": beamc_batch_errors,
            "categories": dict(sorted(cat_counts.items())),
            "executed_opcode_coverage": dict(sorted(exec_opcode_hist.items(), key=lambda kv: int(kv[0].split(":")[0]))),
            "bridge_skip_reasons": dict(lean_skips.most_common()),
            "bridge_skip_unsupported_opcodes": dict(skip_opcode_hist.most_common()),
            "timings_sec": {
                "otp_compile": round(t_comp, 2),
                "otp_erl": round(t_erl, 2),
                "lean_spec": round(t_lean, 2),
                "beamc_native": round(t_beamc, 2),
                "total": round(elapsed, 2),
            },
            "three_way_mismatches_sample": three_way_mismatches[:20],
            "two_way_mismatches_sample": two_way_mismatches[:10],
        }

        print(
            f"[BEAM 3-way] total={len(modules)} "
            f"3-way={three_way_matched}/{three_way_executed} "
            f"(mismatches={len(three_way_mismatches)}) "
            f"bridge_skipped={two_way_skipped_by_bridge} "
            f"(otp==beamc: {two_way_matched}/{two_way_skipped_by_bridge}) "
            f"({elapsed:.2f}s)"
        )
        print(f"  Executed BEAM opcodes covered: {len(exec_opcode_hist)}")
        print(f"  Bridge skip reasons: {dict(lean_skips.most_common(10))}")
        for m in three_way_mismatches[:10]:
            print("  3-WAY MISMATCH:", json.dumps({k: v for k, v in m.items() if k != "src"}))
        for m in two_way_mismatches[:5]:
            print("  2-WAY MISMATCH (erl vs beamc):", json.dumps({k: v for k, v in m.items() if k != "src"}))

        if args.json_out:
            args.json_out.write_text(json.dumps(report, indent=2))

        def key_of(m):
            return json.dumps(m.get("erl")), json.dumps(m.get("lean")), json.dumps(m.get("beamc"))

        # Recorded mismatches: 3-way ones, and OTP/beamc ones of programs the runner skips
        # (Lean column null).
        mismatches = three_way_mismatches + two_way_mismatches

        skipped_text = ",".join(map(str, skipped_ids)) or "-"
        if args.write_known:
            # A --v1-count run writes the v1 section only: the v0 entries stay in
            # known_module.tsv (pass it with --known).
            with open(args.write_known, "w") as fh:
                fh.write(f"# diff_beam.py --seed {args.seed} --count {args.count}{v1_tag}: accepted mismatches\n"
                         f"#SF{v1_tag} executed={three_way_executed} skipped={two_way_skipped_by_bridge} "
                         f"skipped_ids={skipped_text}\n"
                         "# id\tOTP\tLean\tbeamc\tlabel\n")
                for m in mismatches:
                    if args.v1_count and m["id"] < V1_BASE:
                        continue
                    e, l, b = key_of(m)
                    fh.write(f"{m['id']}\t{e}\t{l}\t{b}\t-\n")
        if args.known:
            known, counts = {}, None
            for path in args.known:
                for line in path.read_text().splitlines():
                    if line.startswith("#SF "):
                        fields = dict(kv.split("=") for kv in line.split()[1:])
                        if int(fields.get("v1", 0)) == args.v1_count:
                            counts = fields
                        continue
                    if not line or line.startswith("#"):
                        continue
                    kid, e, l, b, _label = line.split("\t")
                    if int(kid) in known:
                        sys.exit(f"--known: duplicate id {kid}")
                    known[int(kid)] = (e, l, b)
            if counts is None:
                sys.exit(f"--known: no '#SF executed=N skipped=N' line for v1={args.v1_count}")
            found = {m["id"]: key_of(m) for m in mismatches}
            new = [m for m in mismatches if known.get(m["id"]) != key_of(m)]
            # Every recorded entry must recur with the same OTP, Lean and beamc results; one
            # that now agrees, is skipped or no longer runs fails as well.
            gone = sorted(i for i in known if found.get(i) != known[i])
            # The skipped programs themselves, not only their number, are part of the record.
            coverage = (int(counts["executed"]) != three_way_executed
                        or int(counts["skipped"]) != two_way_skipped_by_bridge
                        or counts.get("skipped_ids", skipped_text) != skipped_text)
            for m in new:
                print("  NEW MISMATCH:", json.dumps({k: v for k, v in m.items() if k != "src"}))
            if gone:
                print(f"  RECORDED BUT NOT REPRODUCED (fixed, skipped or changed): {gone}")
                print(f"  a spec fix shrinks the list in the same PR: rerun with "
                      f"--write-known {args.known[-1]}, keep the labels of the entries that remain")
            if coverage:
                print(f"  COVERAGE CHANGED: executed {three_way_executed} (recorded {counts['executed']}), "
                      f"skipped {two_way_skipped_by_bridge} (recorded {counts['skipped']}), "
                      f"skipped ids {skipped_text} (recorded {counts.get('skipped_ids', 'not recorded')})")
            print(f"  known: {len(mismatches) - len(new)} accepted, {len(new)} new or changed, "
                  f"{len(gone)} not reproduced")
            fail = bool(new or gone or coverage or beamc_batch_errors)
        else:
            fail = (len(three_way_mismatches) + len(two_way_mismatches) + len(beamc_batch_errors)) > 0
        sys.exit(1 if fail else 0)


if __name__ == "__main__":
    main()
