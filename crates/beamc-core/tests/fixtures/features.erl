-module(features).
-export([tout/1, anon/1, rfield/1, access/1, bins/2, mk/1, maps1/2, flt/2, recs/1, nrec/2, catcher/1, tryer/2, recv/1, funs/2, big/0, strs/1, utf/1, setel/2, applyit/3, gr/2, lit/0]).
-record(r, {a, b = 2, c}).
-record #nr{a = 1, b}.
bins(<<A:8, B:16/little-signed, C:3, Rest/bits>>, X) -> <<X:32, A, B:64/float, C:4, Rest/bitstring, "abc">>;
bins(<<"hdr", T/binary>>, Y) when byte_size(T) > 2 -> {T, <<Y/utf8>>};
bins(_, _) -> error.
mk(N) -> [N | {N, N}].
maps1(#{a := A, b := B} = M, K) -> M#{a => A + B, K => 1};
maps1(M, K) -> maps:get(K, M#{c := 3}).
flt(X, Y) when is_float(X) -> X * Y + 1.5 / X;
flt(X, _) -> X.
recs(R) -> R#r{a = 5, c = R#r.b}.
nrec(#nr{a = A} = R, V) -> {R#nr{b = V}, A, R#nr.b};
nrec(X, _) -> #nr{b = X}.
catcher(X) -> catch (X + 1).
tryer(F, A) -> try F(A) of {ok, V} -> V; Other -> Other catch throw:T -> {thrown, T}; error:E:S -> {err, E, S} after io:format("done") end.
recv(T) -> receive {a, X} -> X; {b, Y} when Y > 1 -> Y after T -> timeout end.
funs(L, K) -> lists:map(fun(X) -> X + K end, L) ++ [fun erlang:abs/1, fun lists:reverse/1].
big() -> 123456789012345678901234567890 + 18446744073709551616 + (-99999999999999999999999).
strs(S) -> "hello" ++ S.
utf(<<C/utf8, R/binary>>) -> {C, R}; utf(<<C/utf16, R/binary>>) -> {C, R}.
setel(T, V) -> setelement(3, setelement(2, T, V), V).
applyit(M, F, A) -> apply(M, F, A).
gr(X, Y) when X =:= Y; X == 1.0; is_tuple(X), tuple_size(X) =:= 2; is_function(Y, 2) -> true; gr(_, _) -> false.
lit() -> {#{a => [1,2.5,<<1,2,3:4>>], "k" => {x, -5}}, 1 bsl 100, fun lists:sum/1}.
anon(R) -> R#_{a = 9}.
rfield(R) -> R#nr.a.
access(R) when is_record(R, nr) -> yes; access(_) -> no.
tout(T) -> try receive _ -> ok after T -> timeout end catch error:timeout_value -> caught end.
