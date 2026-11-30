%% Binary-matching loops exercising beamc's inline match contexts: every fast-path size and
%% endianness/signedness, a slow-path size (24 bits), unaligned bitstrings and a trailing
%% function_clause. Compiled with OTP 29 `erlc` by `perf_tests.rs`, results are checked
%% against an independent C reference in `perf_harness.c` (`bs_selftest`).
-module(bs_kernels).
-export([u8/2, s8/2, u16be/2, s16be/2, u16le/2, u32be/2, s32le/2, u24/2, bits3/2, skip16/2]).

u8(<<X:8, R/binary>>, A) -> u8(R, A + X);
u8(<<>>, A) -> A.

s8(<<X:8/signed, R/binary>>, A) -> s8(R, A + X);
s8(<<>>, A) -> A.

u16be(<<X:16, R/binary>>, A) -> u16be(R, A + X);
u16be(<<>>, A) -> A.

s16be(<<X:16/signed, R/binary>>, A) -> s16be(R, A + X);
s16be(<<>>, A) -> A.

u16le(<<X:16/little, R/binary>>, A) -> u16le(R, A + X);
u16le(<<>>, A) -> A.

u32be(<<X:32, R/binary>>, A) -> u32be(R, A + X);
u32be(<<>>, A) -> A.

s32le(<<X:32/little-signed, R/binary>>, A) -> s32le(R, A + X);
s32le(<<>>, A) -> A.

u24(<<X:24, R/binary>>, A) -> u24(R, A + X);
u24(<<>>, A) -> A.

bits3(<<X:3, R/bitstring>>, A) -> bits3(R, A + X);
bits3(<<>>, A) -> A.

skip16(<<_:16, X:8, R/binary>>, A) -> skip16(R, A + X);
skip16(<<>>, A) -> A.
