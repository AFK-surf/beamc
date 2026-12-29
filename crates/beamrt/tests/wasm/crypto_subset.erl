%% Guest side of the Wasm crypto subset gate (scripts/test-beamc-wasm-crypto.py).
%% `diff` and `soft_rt` print the same bytes as OTP 29's crypto under `erl`; `wasm_only`
%% prints what only the Wasm subset is held to; `low_entropy` drives a host check.
%% Output goes through erlang:display_string/2 and w/1 so no stdlib module is linked
%% besides rand and lists.
-module(crypto_subset).
-export([main/1]).

-define(ALGS, [sha, sha224, sha256, sha384, sha512, md5]).
-define(OTHER_ALGS, [sha3_256, md4, ripemd160, blake2b, sha512_256]).
-define(MIB, 1048576).

main(["diff"]) ->
    vectors(),
    boundaries(),
    hmacs(),
    random_iodata(),
    equals(),
    exors(),
    random_sizes(),
    errors(),
    immutability();
main(["wasm_only"]) ->
    wasm_only();
main(["mldsa"]) ->
    mldsa();
main(["low_entropy"]) ->
    %% The host fails random bytes from this first write on.
    line("armed"),
    [out({low_entropy, N}, try_(fun() -> crypto:strong_rand_bytes(N) end)) || N <- [1, 16, 65537]],
    ok;
main(["soft_rt"]) ->
    soft_rt();
main(["app"]) ->
    app().

%% NIST / RFC messages, boundary lengths around every block size and the 20000-byte cutoff.
vectors() ->
    Messages = [<<"abc">>, <<>>,
                <<"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq">>,
                <<"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn"
                  "hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu">>,
                binary:copy(<<"a">>, 1000000)],
    [out({vector, A, I}, crypto:hash(A, M)) || A <- ?ALGS, {I, M} <- enum(Messages)],
    ok.

boundaries() ->
    Lengths = [0, 1, 55, 56, 63, 64, 65, 111, 112, 119, 120, 127, 128, 129, 191, 192, 1000,
               19999, 20000, 20001, 40001],
    [begin
         Data = pattern(L),
         {Head, Tail} = split_binary(Data, L div 2),
         Stream = crypto:hash_final(crypto:hash_update(crypto:hash_update(crypto:hash_init(A), Head), Tail)),
         out({boundary, A, L}, {crypto:hash(A, Data), crypto:hash(A, binary_to_list(Data)), Stream,
                                crypto:mac(hmac, A, <<"key">>, Data)})
     end || A <- ?ALGS, L <- Lengths],
    ok.

%% RFC 4231 and RFC 2202 inputs for every algorithm, keys at and around the block sizes,
%% keys far longer than a block, and keys and texts as nested iodata.
hmacs() ->
    Aa = fun(N) -> binary:copy(<<16#aa>>, N) end,
    Cases = [{binary:copy(<<16#0b>>, 20), <<"Hi There">>},
             {binary:copy(<<16#0b>>, 16), <<"Hi There">>},
             {<<"Jefe">>, <<"what do ya want for nothing?">>},
             {Aa(20), binary:copy(<<16#dd>>, 50)},
             {Aa(16), binary:copy(<<16#dd>>, 50)},
             {list_to_binary(seq(1, 25)), binary:copy(<<16#cd>>, 50)},
             {binary:copy(<<16#0c>>, 20), <<"Test With Truncation">>},
             {Aa(80), <<"Test Using Larger Than Block-Size Key - Hash Key First">>},
             {Aa(80), <<"Test Using Larger Than Block-Size Key and Larger Than One Block-Size Data">>},
             {Aa(131), <<"Test Using Larger Than Block-Size Key - Hash Key First">>},
             {Aa(131), <<"This is a test using a larger than block-size key and a larger than "
                         "block-size data. The key needs to be hashed before being used by the "
                         "HMAC algorithm.">>},
             {<<>>, <<>>},
             {<<>>, <<"empty key">>},
             {pattern(63), pattern(300)},
             {pattern(64), pattern(64)},
             {pattern(65), <<>>},
             {pattern(127), pattern(1)},
             {pattern(128), pattern(128)},
             {pattern(129), pattern(129)},
             {pattern(200), pattern(1000)},
             {pattern(?MIB), pattern(5000)},
             {[<<"Je">>, [$f | <<"e">>]], [[<<"what do ya want ">>], "for" | <<" nothing?">>]},
             {[Aa(100), [[16#aa, Aa(30)]] | <<16#aa>>], [pattern(70), [] | pattern(10)]}],
    [out({hmac, A, I}, crypto:mac(hmac, A, K, D)) || A <- ?ALGS, {I, {K, D}} <- enum(Cases)],
    ok.

%% Seeded random data as random nested iodata through hash/2, a randomly chunked
%% hash_update/2 stream and mac/4.
random_iodata() ->
    _ = rand:seed(exsss, {1, 2, 3}),
    Sizes = [rand:uniform(3000) - 1 || _ <- seq(1, 150)] ++ [20000, 20001, 65536, 70001, 250000],
    [begin
         A = pick(?ALGS),
         Bin = rand:bytes(Size),
         Key = rand:bytes(rand:uniform(300) - 1),
         Stream = lists:foldl(fun(Chunk, S) -> crypto:hash_update(S, iodata(Chunk)) end,
                              crypto:hash_init(A), chunks(Bin)),
         out({random, I, A, Size}, {crypto:hash(A, iodata(Bin)), crypto:hash_final(Stream),
                                    crypto:mac(hmac, A, iodata(Key), iodata(Bin))})
     end || {I, Size} <- enum(Sizes)],
    ok.

equals() ->
    Sub = fun(B) -> <<_:3, S:(byte_size(B))/binary, _:5>> = <<0:3, B/binary, 0:5>>, S end,
    P = pattern(1000),
    Cases = [{<<>>, <<>>}, {<<"a">>, <<"a">>}, {<<"a">>, <<"b">>}, {P, P},
             {P, <<(binary:part(P, 0, 999))/binary, 0>>}, {P, <<0, (binary:part(P, 1, 999))/binary>>},
             {P, Sub(P)}, {Sub(P), binary:copy(P)}, {binary:part(P, 1, 32), binary:part(P, 1, 32)},
             {crypto:hash(sha256, P), crypto:hash(sha256, P)}, {crypto:hash(sha256, P), crypto:hash(sha256, <<>>)}],
    [out({equals, I}, try_(fun() -> crypto:hash_equals(X, Y) end)) || {I, {X, Y}} <- enum(Cases)],
    ok.

exors() ->
    _ = rand:seed(exsss, {4, 5, 6}),
    [begin
         {X, Y} = {rand:bytes(Size), rand:bytes(Size)},
         out({exor, Size}, crypto:exor(iodata(X), iodata(Y)))
     end || Size <- [0, 1, 7, 8, 9, 64, 1000, 19999, 20000, 20001, 40000, 70001]],
    P = pattern(40000),
    Cases = [{<<"a">>, <<>>}, {<<>>, <<"a">>}, {<<"ab">>, <<"a">>}, {P, binary:part(P, 0, 39999)},
             {P, binary:part(P, 0, 20000)}, {binary:part(P, 0, 20000), P}, {foo, <<"a">>}, {<<"a">>, foo},
             {[256], <<"a">>}, {<<1:3>>, <<1:3>>}, {[<<"a">> | foo], <<"a">>}],
    [out({exor_error, I}, try_(fun() -> crypto:exor(X, Y) end)) || {I, {X, Y}} <- enum(Cases)],
    ok.

random_sizes() ->
    [begin
         R = try_(fun() -> crypto:strong_rand_bytes(N) end),
         out({strong_rand_bytes, N}, case R of {ok, B} -> {is_binary(B), byte_size(B)}; _ -> R end)
     end || N <- [0, 1, 32, 65535, 65536, 65537, ?MIB]],
    out(distinct, crypto:strong_rand_bytes(32) =/= crypto:strong_rand_bytes(32)).

errors() ->
    K = <<"key">>,
    D = <<"data">>,
    Big = binary:copy(<<"a">>, 20001),
    BadData = [foo, [256], [-1], [1 | 2], <<1:3>>, [<<1:3>>], [[[[[foo]]]]], 1.0, #{},
               [binary:copy(<<"a">>, 30000), foo], [<<"a">> | foo]],
    Good = crypto:hash_init(sha256),
    Cases =
        [{hash, Alg, Data} || Alg <- [foo, "sha", 1, {sha256}, sha256], Data <- [<<"a">>, Big | BadData]] ++
        [{hash, Alg, foo} || Alg <- ?OTHER_ALGS] ++
        [{hash_init, Alg} || Alg <- [foo, "sha", 1, {sha}, undefined]] ++
        [{hash_update, State, Data} || State <- [good, foo, <<1, 2, 3>>, <<>>, 1, []],
                                       Data <- [<<"a">>, Big | BadData]] ++
        [{hash_final, State} || State <- [foo, <<1, 2, 3>>, <<>>, 1, [], <<16#c7>>]] ++
        %% hmac over sha3_256 succeeds natively: only its failing combinations are compared.
        [{mac, Type, Sub, Key, Text} ||
            Type <- [hmac, foo, "hmac"], Sub <- [sha256, foo, undefined, "sha256", {sha256}, sha3_256],
            Key <- [K, foo, [256], [K | K]], Text <- [D, foo, [256], [1 | 2], <<1:3>>, [D | D]],
            not (Type =:= hmac andalso Sub =:= sha3_256 andalso
                 lists:member(Key, [K, [K | K]]) andalso lists:member(Text, [D, [D | D]]))] ++
        [{mac, cmac, aes_128_cbc, foo, D}, {mac, poly1305, undefined, <<0:128>>, D},
         {mac, poly1305, undefined, <<0:256>>, foo}, {mac, poly1305, undefined, foo, D}] ++
        [{hash_equals, X, Y} || {X, Y} <- [{<<"ab">>, <<"abc">>}, {<<"abc">>, <<"ab">>}, {"ab", "ab"},
                                           {<<"a">>, "a"}, {<<1:3>>, <<1:3>>}, {<<1:9>>, <<1:9>>},
                                           {foo, foo}, {<<>>, []}]] ++
        [{strong_rand_bytes, N} || N <- [-1, foo, 1.0, 1 bsl 70, 1 bsl 32, [], <<1>>]],
    [out({error, I, brief(C)}, try_(fun() -> call(C, Good) end)) || {I, C} <- enum(Cases)],
    ok.

call({hash, A, Data}, _) -> crypto:hash(A, Data);
call({hash_init, A}, _) -> crypto:hash_init(A);
call({hash_update, good, Data}, Good) -> crypto:hash_final(crypto:hash_update(Good, Data));
call({hash_update, S, Data}, _) -> crypto:hash_update(S, Data);
call({hash_final, S}, _) -> crypto:hash_final(S);
call({mac, T, S, K, D}, _) -> crypto:mac(T, S, K, D);
call({hash_equals, X, Y}, _) -> crypto:hash_equals(X, Y);
call({strong_rand_bytes, N}, _) -> crypto:strong_rand_bytes(N).

%% A state stays usable after it is updated or finalized, including in another process.
immutability() ->
    [begin
         S0 = crypto:hash_init(A),
         S1 = crypto:hash_update(S0, pattern(100)),
         F1 = crypto:hash_update(S1, <<"left">>),
         F2 = crypto:hash_update(S1, pattern(300)),
         D1 = crypto:hash_final(S1),
         Self = self(),
         spawn(fun() -> Self ! {forked, crypto:hash_final(crypto:hash_update(S1, <<"left">>))} end),
         Remote = receive {forked, R} -> R end,
         out({immutable, A}, {crypto:hash_final(S0), D1, crypto:hash_final(F1), crypto:hash_final(F2),
                              crypto:hash_final(S1), crypto:hash_final(F1), Remote,
                              crypto:hash_final(crypto:hash_update(S0, pattern(100))) =:= D1})
     end || A <- ?ALGS],
    ok.

%% Algorithms OTP knows but the subset leaves out, and states that are not one.
wasm_only() ->
    mldsa(),
    out(notsup_generate_key, try_(fun() -> crypto:generate_key(ecdh, x25519) end)),
    out(notsup_sign, try_(fun() -> crypto:sign(ecdsa, sha256, <<"m">>, [<<1>>, secp256r1]) end)),
    out(notsup_verify, try_(fun() -> crypto:verify(ecdsa, sha256, <<"m">>, <<"s">>, [<<1>>, secp256r1]) end)),
    [begin
         [out({notsup_hash, A, N}, try_(fun() -> crypto:hash(A, binary:copy(<<"a">>, N)) end))
          || N <- [0, 3, 20000, 20001, 100000]],
         out({notsup_hash_iolist, A}, try_(fun() -> crypto:hash(A, [binary:copy(<<"a">>, 20000), $a]) end)),
         out({notsup_init, A}, try_(fun() -> crypto:hash_init(A) end)),
         out({notsup_hmac, A}, try_(fun() -> crypto:mac(hmac, A, <<"k">>, <<"d">>) end))
     end || A <- ?OTHER_ALGS],
    out(notsup_cmac, try_(fun() -> crypto:mac(cmac, aes_128_cbc, <<0:128>>, <<"d">>) end)),
    out(notsup_poly1305, try_(fun() -> crypto:mac(poly1305, undefined, <<0:256>>, <<"d">>) end)),
    _ = rand:seed(exsss, {1, 2, 3}),
    [begin
         S = crypto:hash_update(crypto:hash_init(A), pattern(77)),
         Size = byte_size(S),
         Bad = [{random, rand:bytes(Size)}, {truncated, binary:part(S, 0, Size - 1)},
                {half, binary:part(S, 0, Size div 2)}, {extended, <<S/binary, 0>>}, {atom, foo}],
         [begin
              out({bad_state_update, A, Kind}, try_(fun() -> crypto:hash_update(B, <<"a">>) end)),
              out({bad_state_final, A, Kind}, try_(fun() -> crypto:hash_final(B) end))
          end || {Kind, B} <- Bad]
     end || A <- ?ALGS],
    ok.

%% ML-DSA-87. OTP gives these results too, over OpenSSL 3.5 or later.
mldsa() ->
    {Pub, Priv} = crypto:generate_key(mldsa87, []),
    out(mldsa_sizes, {byte_size(Pub), byte_size(Priv), element(1, crypto:generate_key(mldsa87, [])) =:= Pub}),
    Msg = pattern(100000),
    Sign = fun(Data, Key) -> crypto:sign(mldsa87, none, Data, Key) end,
    Verify = fun(Data, Sig, Key) -> crypto:verify(mldsa87, none, Data, Sig, Key) end,
    Sig = Sign(iodata(Msg), Priv),
    <<First, Rest/binary>> = Sig,
    out(mldsa_random, {byte_size(Sig), Sign(Msg, Priv) =/= Sig}),
    Seed = pattern(32),
    out(mldsa_keys, [byte_size(Sign(Msg, Key)) || Key <- [{expandedkey, Priv}, {seed, Seed}, unaligned(Priv)]]),
    Checks = [{Msg, Sig, Pub}, {iodata(Msg), unaligned(Sig), unaligned(Pub)}, {{digest, Msg}, Sig, Pub},
              {<<Msg/binary, 0>>, Sig, Pub}, {<<>>, Sig, Pub}, {Msg, <<(First bxor 1), Rest/binary>>, Pub},
              {Msg, Rest, Pub}, {Msg, <<>>, Pub}, {Msg, Sign(Msg, {seed, Seed}), Pub},
              {Msg, <<Sig/binary, 0>>, Pub}, {Msg, foo, Pub}, {Msg, Sig, <<"x">>}, {Msg, Sig, foo},
              {foo, Sig, Pub}, {[Msg, foo], Sig, Pub}, {{digits, Msg}, Sig, Pub}, {{digest}, Sig, Pub}],
    [out({mldsa_verify, I}, try_(fun() -> Verify(D, S, K) end)) || {I, {D, S, K}} <- enum(Checks)],
    Bad = [{none, Msg, <<1, 2>>}, {none, Msg, {seed, <<1, 2>>}}, {none, Msg, {expandedkey, Seed}},
           {none, Msg, {seed, foo}}, {none, Msg, {foo, Priv}}, {none, Msg, foo}, {none, foo, Priv},
           {none, foo, foo}, {shafoo, Msg, Priv}, {"none", Msg, Priv}],
    [out({mldsa_sign_error, I}, try_(fun() -> crypto:sign(mldsa87, T, D, K) end)) || {I, {T, D, K}} <- enum(Bad)],
    out(mldsa_params, try_(fun() -> crypto:generate_key(mldsa87, foo) end)).

%% OTP's crypto application starts from its own crypto.app. A standalone program has no
%% boot script or code server: kernel and stdlib stand in as library applications and
%% the application file is read the way application_controller reads it.
app() ->
    case whereis(application_controller) of
        undefined ->
            Library = fun(Name, Deps) -> {application, Name, [{vsn, "0"}, {modules, []}, {registered, []},
                                                               {applications, Deps}]} end,
            {ok, _} = application_controller:start(Library(kernel, [])),
            ok = application:start(kernel),
            ok = application:load(Library(stdlib, [kernel])),
            ok = application:start(stdlib);
        _ -> ok
    end,
    {ok, Text} = prim_file:read_file(filename:join(code:lib_dir(crypto), "ebin/crypto.app")),
    {ok, Tokens, _} = erl_scan:string(binary_to_list(Text)),
    {ok, Spec} = erl_parse:parse_term(Tokens),
    out(load, application:load(Spec)),
    out(ensure_all_started, application:ensure_all_started(crypto)),
    out(vsn, application:get_key(crypto, vsn)),
    out(env, application:get_env(crypto, rand_cache_size)),
    out(running, lists:keymember(crypto, 1, application:which_applications())),
    S = crypto:hash_update(crypto:hash_init(sha256), "ab"),
    out(calls, {crypto:hash(sha, "abc"), crypto:hash_final(crypto:hash_update(S, <<"c">>)),
                crypto:mac(hmac, sha512, <<"key">>, [<<"da">>, $t | <<"a">>]),
                crypto:hash_equals(<<"x">>, <<"x">>), byte_size(crypto:strong_rand_bytes(48))}),
    out(errors, {try_(fun() -> crypto:hash(foo, <<"a">>) end), try_(fun() -> crypto:mac(hmac, sha256, <<"k">>, foo) end)}).

%% Large inputs run across many reactor steps while a high-priority ticker keeps printing.
soft_rt() ->
    Ticker = spawn_opt(fun ticker/0, [{priority, high}]),
    {Worker, Ref} = spawn_opt(fun soft_rt_work/0, [monitor, {priority, low}]),
    receive {'DOWN', Ref, process, Worker, Reason} -> normal = Reason end,
    Ticker ! stop,
    ok.

ticker() ->
    receive
        stop -> ok
    after 1 ->
        erlang:display_string(stdout, <<"tick\n">>),
        ticker()
    end.

soft_rt_work() ->
    big_groups(),
    true = erlang:garbage_collect(),
    next_step(),
    group(random, fun() -> byte_size(crypto:strong_rand_bytes(64 * ?MIB)) end).

big_groups() ->
    Chunk = pattern(?MIB),
    %% 64 copies of one MiB and a byte, so each MiB starts elsewhere in the pattern.
    Big = binary:part(binary:copy(<<Chunk/binary, 0>>, 64), 0, 64 * ?MIB),
    Io = big_iodata(Chunk, 64),
    Key = pattern(200),
    %% Building 64 MiB inputs is not crypto work: keep it out of the measured steps.
    next_step(),
    group(hash_binary, fun() -> crypto:hash(sha256, Big) end),
    group(mac_binary, fun() -> crypto:mac(hmac, sha512, Key, Big) end),
    group(hash_iodata, fun() -> crypto:hash(sha, Io) end),
    group(mac_iodata, fun() -> crypto:mac(hmac, md5, [Key, [<<"k">>]], Io) end),
    group(stream, fun() ->
        Stream = lists:foldl(fun(I, S) -> crypto:hash_update(S, binary:part(Big, (I rem 16) * 4 * ?MIB, 4 * ?MIB)) end,
                             crypto:hash_init(sha384), seq(0, 24)),
        crypto:hash_final(Stream)
    end).

%% One MiB per element: a byte, sub-binaries and a binary tail, nested right.
big_iodata(_, 0) -> [];
big_iodata(Chunk, N) ->
    Entry = [N band 255, binary:part(Chunk, 1, 1000),
             [binary:part(Chunk, 1001, 500000) | binary:part(Chunk, 501001, ?MIB - 501001)]],
    [Entry, big_iodata(Chunk, N - 1)].

%% Ends the reactor step: the host's clock stands still during a step, so the timer cannot
%% expire before the next one.
next_step() ->
    receive after 1 -> ok end.

group(Name, Fun) ->
    line(["start ", atom_to_list(Name)]),
    Result = Fun(),
    line(["finish ", atom_to_list(Name)]),
    out(Name, Result).

%% Helpers.

try_(Fun) ->
    try Fun() of
        Value -> {ok, Value}
    catch
        Class:Reason -> {Class, Reason}
    end.

out(Label, Value) -> line(w({Label, Value})).

line(Text) -> erlang:display_string(stdout, iolist_to_binary([Text, $\n])).

enum(List) -> lists:zip(seq(1, length(List)), List).

seq(From, To) when From > To -> [];
seq(From, To) -> [From | seq(From + 1, To)].

pick(List) -> lists:nth(rand:uniform(length(List)), List).

%% Deterministic bytes without crypto or rand.
pattern(N) when N > 4096 -> binary:part(binary:copy(pattern(4096), N div 4096 + 1), 0, N);
pattern(N) -> << <<((I * 2654435761) bsr 7 band 255)>> || I <- seq(1, N) >>.

%% Random split points, each piece as random iodata.
chunks(<<>>) -> [];
chunks(Bin) ->
    {Chunk, Rest} = split_binary(Bin, rand:uniform(byte_size(Bin) + 1) - 1),
    [Chunk | chunks(Rest)].

iodata(<<>>) ->
    pick([<<>>, [], [[]], [<<>> | <<>>], [[], <<>>]]);
iodata(Bin) when byte_size(Bin) =< 3 ->
    pick([Bin, binary_to_list(Bin), [Bin], unaligned(Bin)]);
iodata(Bin) ->
    {A, B} = split_binary(Bin, rand:uniform(byte_size(Bin)) - 1),
    case rand:uniform(8) of
        1 -> Bin;
        2 when byte_size(Bin) =< 64 -> binary_to_list(Bin);
        2 -> [iodata(A) | iodata(B)];
        3 -> [iodata(A) | B];
        4 -> [iodata(A), iodata(B)];
        5 -> [[iodata(A)], [], iodata(B)];
        6 -> binary:part(<<0, Bin/binary, 0>>, 1, byte_size(Bin));
        7 -> unaligned(Bin);
        8 -> case A of <<Byte, Rest/binary>> -> [Byte, iodata(Rest) | iodata(B)]; <<>> -> [iodata(B)] end
    end.

%% A binary whose bytes start 3 bits into another.
unaligned(Bin) ->
    Size = byte_size(Bin),
    <<_:3, Sub:Size/binary, _:5>> = <<7:3, Bin/binary, 0:5>>,
    Sub.

%% An input with long binaries and lists shortened, for labels.
brief(T) when is_binary(T), byte_size(T) > 8 -> {binary, byte_size(T)};
brief(T) when is_tuple(T) -> list_to_tuple([brief(E) || E <- tuple_to_list(T)]);
brief([H | T]) -> [brief(H) | brief(T)];
brief(T) -> T.

%% io_lib:write/1 without io_lib: binaries in hex, printable lists as strings.
w(T) when is_integer(T) -> integer_to_list(T);
w(T) when is_float(T) -> float_to_list(T, [short]);
w(T) when is_atom(T) -> atom_to_list(T);
w(T) when is_binary(T) -> ["<<", [hex(B) || <<B>> <= T], ">>"];
w(T) when is_bitstring(T) -> ["<<", integer_to_list(bit_size(T)), " bits>>"];
w(T) when is_tuple(T) -> ["{", join(tuple_to_list(T)), "}"];
w([]) -> "[]";
w(T) when is_list(T) ->
    case printable(T) of
        true -> [$", T, $"];
        false -> ["[", list_body(T), "]"]
    end;
w(T) when is_map(T) -> "#{map}";
w(T) when is_pid(T) -> "<pid>";
w(T) when is_reference(T) -> "#Ref";
w(_) -> "#Other".

join([]) -> [];
join([H]) -> w(H);
join([H | T]) -> [w(H), $, | join(T)].

list_body([H]) -> w(H);
list_body([H | T]) when is_list(T) -> [w(H), $, | list_body(T)];
list_body([H | T]) -> [w(H), $| | w(T)].

printable([C | T]) when is_integer(C), C >= 32, C =< 126, C =/= $", C =/= $\\ ->
    T =:= [] orelse printable(T);
printable(_) -> false.

hex(B) -> [hex_digit(B bsr 4), hex_digit(B band 15)].

hex_digit(D) when D < 10 -> $0 + D;
hex_digit(D) -> $a + D - 10.
