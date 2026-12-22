%% A fun term from outside (ETF NEW_FUN_EXT through binary_to_term/1) that names a function of this
%% program without its identity never runs the program's code (closed U-RT-NEWFUN-ETF). For a
%% fun without and one with free variables, each case changes fields of term_to_binary(F), and the
%% decoded fun G is called every way a fun is: G(Args), erlang:apply/2 (static and through
%% erlang:apply/3), in a spawned process, by a higher-order function, and as a tail call.
%% It prints, per case, {Fun, Case, Calls, {ran, Ran}, Identity}:
%%   Calls     the distinct answers of all the calls (`badfun`: {badfun, G} with G itself),
%%   Ran       whether the program's lambda body ran in any of them,
%%   Identity  {G =:= F, G == F, the size of #{F => f, G => g}, term_to_binary(G) is the bytes G was
%%             decoded from, fun_info type / module / arity / env agree with the bytes}.
%% Every case changes Uniq by a value of its own (OTP interns a decoded fun by Uniq and Index, the
%% first bytes winning). otp/0's cases print the same on OTP 29.1.2 (`erl -s`). The identity is the 16-byte Uniq:
%% `intact` (the control) and `old_uniq` (only the legacy OldUniq field changed) are F itself on OTP,
%% and run it. main/0's other cases keep Uniq and change Index, Arity or NumFree: no term_to_binary
%% makes such bytes, and OTP reads past the closure on them, so beamrt's answer (badfun) stands
%% alone there. Compiled with OTP 29.1.2 erlc.
-module(e2e_newfun_etf).
-export([main/0, otp/0, spawned/3]).

main() ->
    otp(),
    run([index, arity, num_free]).

otp() ->
    ets:new(ran, [named_table, public]),
    run([intact, old_uniq, uniq, uniq_old_uniq, uniq_index, uniq_arity, uniq_num_free]),
    spawn1(id(9)).

%% spawn_monitor/1 of the decoded fun itself: a new process enters it with no argument. Prints
%% {spawn1, Case, how the process ended, {ran, Ran}} for the unchanged bytes and a changed Uniq.
spawn1(Z) ->
    F = fun() -> ran(), exit({ended, Z}) end,
    spawn1(intact, F),
    spawn1(uniq, F).

spawn1(Case, F) ->
    G = binary_to_term(change(Case, 48, term_to_binary(F))),
    ets:delete(ran, ran),
    {P, M} = spawn_monitor(G),
    End = receive {'DOWN', M, process, P, Why} ->
              case Why of
                  {{badfun, H}, St} when H =:= G, is_list(St) -> badfun;
                  _ -> Why
              end
          end,
    erlang:display({spawn1, Case, End, {ran, ets:member(ran, ran)}}).

run(Cases) ->
    X = id(7), Y = id({y, 8}),
    F0 = fun(A) -> ran(), {plain, A} end,
    F2 = fun(A) -> ran(), {captured, A, X, Y} end,
    each(Cases, f0, F0, 16),
    each(Cases, f2, F2, 32),
    ok.

each([], _, _, _) -> ok;
each([Case | T], Name, F, K) ->
    one(Name, F, Case, K),
    each(T, Name, F, K + 1).

one(Name, F, Case, K) ->
    Bin = change(Case, K, term_to_binary(F)),
    G = binary_to_term(Bin),
    {arity, Arity} = erlang:fun_info(G, arity),
    Args = ones(Arity),
    ets:delete(ran, ran),
    Calls = distinct([norm(G, call(How, G, Args)) || How <- [direct, apply2, apply3, spawn, map, tail]], []),
    Ran = ets:member(ran, ran),
    Keys = map_size(#{F => f, G => g}),
    erlang:display({Name, Case, Calls, {ran, Ran},
                    {G =:= F, G == F, Keys, term_to_binary(G) =:= Bin, info(G, Bin)}}).

ran() -> ets:insert(ran, {ran}).

ones(0) -> [];
ones(N) -> [1 | ones(N - 1)].

distinct([], Acc) -> Acc;
distinct([X | T], Acc) -> distinct(T, case [Y || Y <- Acc, Y =:= X] of [] -> [X | Acc]; _ -> Acc end).

call(spawn, G, Args) ->
    P = spawn(?MODULE, spawned, [self(), G, Args]),
    receive {P, R} -> R end;
call(How, G, Args) ->
    try {returned, call1(How, G, Args)} catch C:R -> {C, R} end.

call1(direct, G, [A]) -> G(A);
call1(direct, G, [A, B]) -> G(A, B);
call1(apply2, G, Args) -> erlang:apply(G, Args);
call1(apply3, G, Args) -> erlang:apply(id(erlang), id(apply), [G, Args]);
call1(map, G, [A]) -> hd([G(X) || X <- [A]]);
call1(map, G, [A, B]) -> hd([G(X, Y) || X <- [A], Y <- [B]]);
call1(tail, G, Args) -> tail(G, Args).

tail(G, [A]) -> G(A);
tail(G, [A, B]) -> G(A, B).

spawned(To, G, Args) -> To ! {self(), call(direct, G, Args)}.

%% {badfun, G} is `badfun` only when it names G itself
norm(G, {error, {badfun, H}}) when H =:= G -> badfun;
norm(_, Other) -> Other.

%% the decoded fun's fun_info against the bytes: local, this module, the bytes' arity and free
%% variables
info(G, <<131, 112, _:32, Arity, _:16/binary, _:32, NumFree:32, _/binary>>) ->
    {env, Env} = erlang:fun_info(G, env),
    [erlang:fun_info(G, type) =:= {type, local}, erlang:fun_info(G, module) =:= {module, ?MODULE},
     erlang:fun_info(G, arity) =:= {arity, Arity}, length(Env) =:= NumFree].

change(intact, _, B) -> B;
change(uniq, K, <<H:7/binary, U:128, T/binary>>) -> <<H/binary, (U bxor K):128, T/binary>>;
change(uniq_old_uniq, K, B) -> change(old_uniq, K, change(uniq, K, B));
change(uniq_index, K, B) -> change(index, K, change(uniq, K, B));
change(uniq_arity, K, B) -> change(arity, K, change(uniq, K, B));
change(uniq_num_free, K, B) -> change(num_free, K, change(uniq, K, B));
change(index, _, <<H:23/binary, I:32, N:4/binary, T/binary>>) ->
    %% Index and OldIndex, equal in the bytes of any OTP
    M = byte_size(term_to_binary(?MODULE)) - 1,
    <<Mod:M/binary, 97, I, R/binary>> = T,
    <<H/binary, (I bxor 1):32, N/binary, Mod/binary, 97, (I bxor 1), R/binary>>;
change(arity, _, <<H:6/binary, A, T/binary>>) -> <<H/binary, (A + 1), T/binary>>;
change(num_free, _, <<131, 112, Size:32, H:21/binary, N:32, T/binary>>) ->
    <<131, 112, (Size + 2):32, H/binary, (N + 1):32, T/binary, 97, 5>>;
change(old_uniq, _, <<H:31/binary, T/binary>>) ->
    %% Module, OldIndex, OldUniq (an INTEGER_EXT; SMALL_INTEGER_EXT below 256)
    M = byte_size(term_to_binary(?MODULE)) - 1,
    <<Mod:M/binary, OldIndex:2/binary, T1/binary>> = T,
    97 = binary:first(OldIndex),
    T2 = case T1 of
             <<98, U:32, R/binary>> -> <<98, (U bxor 1):32, R/binary>>;
             <<97, U, R/binary>> -> <<97, (U bxor 1), R/binary>>
         end,
    <<H/binary, Mod/binary, OldIndex/binary, T2/binary>>.

id(X) -> X.
