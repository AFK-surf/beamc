%% A dense switch (six or more cases, lowest key 0) dispatches through a jump
%% table that reads its index from s0; the peepholes must keep the copy of the key
%% into s0. decode/1 and sparse/1 switch on an untagged bs_match integer (decode/1
%% is reduced from the PostgreSQL authentication message decoder of pgo), arity/1
%% on a tuple arity (select_tuple_arity).
-module(e2e_raw_dense_switch).
-export([main/0, decode/1, sparse/1, arity/1]).

main() ->
    [erlang:display({decode, decode(B)})
     || B <- [<<0:32>>, <<3:32>>, <<5:32, "salt">>, <<7:32>>, <<8:32, "gss">>,
              <<10:32, "SCRAM-SHA-256", 0, 0>>, <<12:32, "v=final">>, <<13:32>>,
              <<4:32>>]],
    [erlang:display({sparse, sparse(B)})
     || B <- [<<7:32>>, <<3:32>>, <<0:32>>, <<10:32, "rest">>, <<1:32>>, <<11:32>>]],
    [erlang:display({arity, arity(T)})
     || T <- [{a, b, c, d, e}, {}, {a, b, c}, {a, b, c, d, e, f}, {a}, {a, b, c, d, e, f, g},
              {a, b}, {a, b, c, d}, not_a_tuple]],
    ok.

decode(<<0:32/integer>>) -> {ok, authentication_ok};
decode(<<2:32/integer>>) -> {ok, kerberos_v5};
decode(<<3:32/integer>>) -> {ok, cleartext_password};
decode(<<5:32/integer, Salt:4/binary>>) -> {ok, {md5_password, Salt}};
decode(<<6:32/integer>>) -> {ok, scm_credential};
decode(<<7:32/integer>>) -> {ok, gss};
decode(<<9:32/integer>>) -> {ok, sspi};
decode(<<8:32/integer, Rest/binary>>) -> {ok, {gss_continue, Rest}};
decode(<<10:32/integer, Methods/binary>>) -> {ok, {sasl, Methods}};
decode(<<11:32/integer, ServerFirst/binary>>) -> {ok, {sasl_continue, ServerFirst}};
decode(<<12:32/integer, ServerFinal/binary>>) -> {ok, {sasl_final, ServerFinal}};
decode(Payload) -> {error, Payload}.

sparse(<<0:32>>) -> a0;
sparse(<<2:32>>) -> a2;
sparse(<<3:32>>) -> a3;
sparse(<<6:32>>) -> a6;
sparse(<<7:32>>) -> a7;
sparse(<<9:32>>) -> a9;
sparse(<<10:32, M/binary>>) -> {b, M};
sparse(P) -> {error, P}.

arity({}) -> t0;
arity({_}) -> t1;
arity({_, _}) -> t2;
arity({_, _, _}) -> t3;
arity({_, _, _, _}) -> t4;
arity({_, _, _, _, _}) -> t5;
arity({_, _, _, _, _, _}) -> t6;
arity(_) -> other.
