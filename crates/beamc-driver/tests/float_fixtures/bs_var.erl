%% Track 12A fixture: binary matching with run-time segment sizes on inline match-context
%% webs (`<<_:Dec/binary, Key:Len/binary, _/binary>>`, knucleotide's k-mer loop), against
%% OTP: sizes 0, exact fit, one too many, negative, non-integers (atoms incl. `all`, floats,
%% bignums), units 1 / 8 / 16 / 64 (`/bits`, `/binary`, `:N/unit:16`), unaligned starts,
%% heap / refc / sub-binaries, constant skips, and a counting loop with GC.
-module(bs_var).
-export([main/0, main/1, id/1]).

main(_) -> main().

id(X) -> X.

bins() ->
    Big = list_to_binary([X band 255 || X <- lists:seq(1, 300)]),
    <<_:3, Sub/bits>> = Big,
    <<_:8, Sub8/binary>> = Big,
    [<<>>, <<"a">>, <<"hello world">>, Big, Sub8, Sub, <<1:5>>, <<1, 2, 3:4>>].

sizes() ->
    [0, 1, 2, 3, 5, 11, 12, 37, 300, 301, 2400, 2401, -1, -8, foo, all, 1.0, 1 bsl 70, 1 bsl 58].

main() ->
    Bs = [?MODULE:id(B) || B <- bins()],
    Ss = [?MODULE:id(S) || S <- sizes()],
    %% (`kmer/3` catches, so its context is not an inline web: the generic primitives, which
    %% take a run-time atom `all` as "the rest" where OTP fails the match, are not tested
    %% with `all` here.)
    out([kmer(B, D, L) || B <- Bs, D <- Ss, D =/= all, L <- [?MODULE:id(X) || X <- [0, 1, 3, -1, bar]]]),
    out([skip_bits(B, S) || B <- Bs, S <- Ss]),
    out([skip_u16(B, S) || B <- Bs, S <- Ss]),
    out([get_bits(B, S) || B <- Bs, S <- Ss]),
    out([get_u64(B, S) || B <- Bs, S <- Ss]),
    out([const_skips(B) || B <- Bs]),
    out([tail_reuse_const(B) || B <- Bs]),
    out([tail_reuse_var(B, S, T) || B <- Bs, S <- [0, 1, 2, 7], T <- [0, 1, 3, 40, -2]]),
    out([search(B, P) || B <- Bs, is_binary(B), P <- [<<"o">>, <<"l">>, <<1>>, <<"zz">>]]),
    out(count(?MODULE:id(<<"GGTATTTTAATTTATAGTGGTATTTTAATTTATAGT">>), 3)),
    out(count(?MODULE:id(list_to_binary(lists:duplicate(5000, "ACGTTGCA"))), 6)),
    ok.

kmer(Seq, Dec, Len) ->
    try
        <<_:Dec/binary, Key:Len/binary, Rest/binary>> = Seq,
        {Key, byte_size(Rest)}
    catch
        C:R -> {C, R}
    end.

skip_bits(B, S) ->
    case B of
        <<_:S/bits, R/bits>> -> {ok, R};
        _ -> nomatch
    end.

skip_u16(B, S) ->
    case B of
        <<_:S/unit:16, R/bits>> -> {ok, R};
        _ -> nomatch
    end.

get_bits(B, S) ->
    case B of
        <<X:S/bits, R/bits>> -> {X, R};
        _ -> nomatch
    end.

get_u64(B, S) ->
    case B of
        <<X:S/binary-unit:64, _/bits>> -> {bit_size(X), X};
        _ -> nomatch
    end.

const_skips(B) ->
    case B of
        <<_:3, _:5, _:16, A, R/bits>> -> {A, R};
        <<_:1, R/bits>> -> {one, R};
        _ -> nomatch
    end.

%% The context of the first match is reused for the second (`bs_get_tail` must not move
%% it), with a call in between: constant and run-time sizes, `string:bin_search_loop/5`'s
%% shape (a separator search over the rest).
tail_reuse_const(B0) ->
    case B0 of
        <<_:2/binary, Bin/binary>> ->
            case ?MODULE:id(Bin) of
                <<>> -> empty;
                _ ->
                    case Bin of
                        <<_:3/binary, R/binary>> -> {Bin, R};
                        _ -> {short, Bin}
                    end
            end;
        _ -> nomatch
    end.

tail_reuse_var(B0, S, T) ->
    try
        <<_:S/binary, Bin/binary>> = B0,
        _ = ?MODULE:id(Bin),
        <<_:T/binary, R/binary>> = Bin,
        {Bin, R}
    catch
        error:{badmatch, _} -> badmatch
    end.

search(B, Sep) -> search(B, 0, Sep, []).

search(B0, Start, _, Acc) when byte_size(B0) =< Start -> lists:reverse(Acc);
search(B0, Start, Sep, Acc) ->
    <<_:Start/binary, Bin/binary>> = B0,
    case binary:match(Bin, Sep) of
        nomatch -> lists:reverse(Acc);
        {Where, L} ->
            <<_:Where/binary, Found:L/binary, _/binary>> = Bin,
            search(B0, Start + Where + L, Sep, [{Start + Where, Found} | Acc])
    end.

%% knucleotide's shape: every k-mer of length `K`, counted in a map.
count(Seq, K) -> count(Seq, K, byte_size(Seq) - K, #{}).

count(_, _, -1, M) -> lists:sort(maps:to_list(M));
count(Seq, K, Dec, M) ->
    <<_:Dec/binary, Key:K/binary, _/binary>> = Seq,
    M2 = case M of
             #{Key := N} -> M#{Key := N + 1};
             _ -> M#{Key => 1}
         end,
    count(Seq, K, Dec - 1, M2).

out(T) -> io:put_chars([fmt(T), "\n"]).

fmt(X) when is_float(X) ->
    <<H:32, L:32>> = <<X/float>>,
    ["f:", integer_to_list(H), ":", integer_to_list(L)];
fmt(X) when is_integer(X) -> integer_to_list(X);
fmt(X) when is_atom(X) -> atom_to_list(X);
fmt(T) when is_tuple(T) -> ["{", join(tuple_to_list(T)), "}"];
fmt(B) when is_binary(B) -> ["<<", join(binary_to_list(B)), ">>"];
fmt(B) when is_bitstring(B) -> ["<<", integer_to_list(bit_size(B)), "b>>"];
fmt([]) -> "[]";
fmt(L) when is_list(L) -> ["[", join(L), "]"];
fmt(_) -> "?".

join([]) -> [];
join([X]) -> fmt(X);
join([X | T]) -> [fmt(X), "," | join(T)].
