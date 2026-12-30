%% unicode:characters_to_list/2 and characters_to_binary/3 on chardata whose characters are split
%% over binaries, and on refused chardata, whose rest OTP gives in two ways: one for Latin-1 or
%% UTF-8 into UTF-8 or a list (erl_unicode.c), one for everything else (unicode.erl).
%% Expected = OTP 29.1.2 `erl`. An argument gives the first seed and the number of seeds of
%% generated input, of which only a hash is printed. "gc" leaves out the long data of the encodings
%% with the most characters in 8192 bytes: a collection at every allocation copies the list each time.
-module(e2e_unicode_chardata).
-export([main/0, main/1]).

main() ->
    all([utf8, latin1, utf16, {utf16, little}, utf32, {utf32, little}]).

all(Long) ->
    [show(In, D) || D <- fixed(), In <- [utf8, latin1, utf16, {utf16, little}, utf32, {utf32, little}]],
    [show(In, long(In, B)) || In <- Long, B <- lists_seq(0, 13)],
    [begin {In, D} = generated(Seed), show(In, D) end || Seed <- lists_seq(1, 150)],
    ok.

main(["gc"]) ->
    all([utf32, {utf32, little}]);
main([Mode, From, N]) ->
    F = list_to_integer(From),
    [begin
         {In, D} = generated(Seed),
         case Mode of
             "show" -> show(In, D);
             "hash" -> erlang:display({Seed, erlang:phash2([convert(In, Out, D) || Out <- outs()])})
         end
     end || Seed <- lists_seq(F, F + list_to_integer(N) - 1)],
    ok.

outs() -> [list, utf8, latin1, utf16, {utf32, little}].

show(In, D) ->
    erlang:display(text({In, short(D)})),
    [erlang:display(text({Out, short(convert(In, Out, D))})) || Out <- outs()].

convert(In, Out, D) ->
    try
        case Out of
            list -> unicode:characters_to_list(D, In);
            _ -> unicode:characters_to_binary(D, In, Out)
        end
    catch
        C:R:S -> [{M, F, A, _} | _] = S, {C, R, M, F, if is_list(A) -> length(A); true -> A end}
    end.

fixed() ->
    X = 16#110000,
    [[], <<>>, foo, 7, [<<>>], [[]], [[], []], <<1:1>>, [<<1:1>>], [$a | <<3:4>>], [$a, foo], [$a | foo], [X, foo], [X | foo],
     [X, 1.5], [1 bsl 70, foo], [$a, 1 bsl 70, $b], [$a, -(1 bsl 70)], [foo, X], [<<216>>, foo], [X, [<<1:1>>]], [X, <<1:1>>],
     [$a, X, $b], [$a, [$c, X, $d], $b], [$a, [X]], [$a, [[X]]], [$a, [X], []], [[], [X]], [[X] | <<"b">>], [$a, -1],
     [$a, 16#D7FF, 16#E000, 16#FFFE, 16#FFFF, 16#10FFFF], [$a, 16#D800, $b], [$a, 16#DFFF], [$a, 255, 256, $b], [$a, [$c, 300]],
     <<0, 97>>, [<<0>>, <<97>>], [<<0>> | <<97>>], [<<0, 0>>, [<<0>>, <<97>>]], [<<0>>, [<<0>>, [<<0>>, [<<97>>]]]], [<<97>>, <<0, 0>>, [[], <<0>>]],
     [<<195>>, <<165>>], [<<195>>, [], <<165>>], [<<195>> | <<165>>], [<<195>>, <<97>>], [<<195>> | <<97>>], [<<195>>, 97],
     [<<195>>, [], <<97>>], [<<195>>, [<<97>>]], [<<195>>], [[<<195>>], []], [<<195>>, <<>>], [<<195>>, <<165, 98>>, [X, $c], $d],
     [[<<240>>, <<159>>], [<<146>> | <<169>>]], [<<240>>, <<159, 146, 169, 255>>, 97], [<<226>>, <<130>>, <<172, 97>>], [<<226>>, <<130>>, <<97>>],
     [<<240, 65>>], [<<240>>, <<65>>], [<<240>>, <<65>> | <<66, 67>>], [<<240>>, <<65>>, <<66, 67>>], [<<245>>, <<245>>], <<192>>, <<224, 128>>,
     <<237, 160>>, <<237, 160, 128>>, <<240, 128>>, <<244, 144>>, <<244, 144, 128, 128>>, <<226, 65>>, <<248>>, [<<248>>], [$a, [<<255, 1>>], $b],
     [<<255>>], <<97, 196, 172, 98>>, [<<97, 196, 172, 98>>], [<<97, 196, 172, 98>>, $c], [[$a, <<196, 172>>]],
     <<216>>, <<220>>, <<216, 61>>, <<216, 61, 220>>, <<216, 61, 220, 169>>, <<216, 61, 0, 97>>, [<<216>>, <<61>>, <<220>>, <<169>>],
     [<<216>>, <<61, 0>>, <<97, 0>>, $z], [<<216, 61>>, [<<0, 97, 0>>], $z], [<<61>>, <<216>>, <<169>>, <<220, 97>>], [<<61>>, <<216>>, <<0, 97, 98>>, $z],
     [<<61, 216>> | <<0, 97, 98>>], [<<216, 61>> | <<0, 97, 98>>], [<<0, 97, 216>>, []], [[<<0, 97, 216>>], <<0>>], <<0, 97, 220, 0, 0, 98>>,
     <<0, 0, 0>>, <<0, 17>>, <<0, 16>>, <<0, 0, 216>>, <<0, 17, 0, 0>>, <<0, 0, 216, 0>>, <<0, 216, 0, 0>>, <<254, 255, 0>>, <<0, 255, 0>>, <<0, 216, 0>>, <<1>>,
     [<<0>>, <<17, 1, 1>>], [<<0>>, <<17>>, <<1, 1, 1>>],
     skew(<<195, 165, 98, 255, 97>>), [skew(<<195>>), skew(<<165, 0, 97>>), $z], [skew(<<216, 61>>), skew(<<220, 169, 0, 97, 220, 0>>)],
     skew(<<(dup(<<0, 97>>, 5000))/binary, 220, 0, 0, 98>>), [$a | skew(<<0, 0, 0, 98, 0, 0, 216, 0>>)]].

%% The same bytes, not at a byte boundary of the binary they are in.
skew(B) ->
    <<_:3, C/binary>> = <<5:3, B/binary>>,
    C.

%% More than the 8192 bytes that unicode.erl converts at a time: where the cut falls, and what is
%% refused before or after it.
long(In, B) ->
    C = char(In, $a), N = 8192 div byte_size(C), Bad = bad(In),
    case B of
        0 -> dup(C, 3 * N);
        1 -> <<(dup(C, N - 1))/binary, (char(In, 16#1F4A9))/binary, (dup(C, N))/binary>>;
        2 -> <<$a, (dup(C, 2 * N))/binary>>;
        3 -> <<Bad/binary, (dup(C, N))/binary>>;
        4 -> <<(dup(C, N + 5))/binary, Bad/binary>>;
        5 -> [[<<(dup(C, N + 5))/binary, Bad/binary>>], $z];
        6 -> [<<Bad/binary, (dup(C, 2 * N))/binary>>, $z];
        7 -> [$y | <<(dup(C, N))/binary, Bad/binary>>];
        8 -> <<(dup(C, N - 1))/binary, Bad/binary, Bad/binary, (dup(C, N))/binary>>;
        9 -> [dup(C, 2 * N), [16#110000], $z];
        10 -> [binary_part(char(In, 16#1F4A9), 0, 1), <<(dup(C, 2 * N))/binary, Bad/binary>>, $z];
        11 -> dup(C, N);
        12 -> [dup(C, N), $z, dup(C, N + 1), 300, $z];
        13 -> <<(dup(C, N))/binary, 0>>
    end.

dup(B, N) -> list_to_binary([B || _ <- lists_seq(1, N)]).

bad(utf8) -> <<255>>;
bad(latin1) -> <<255>>;
bad(utf16) -> <<16#DC00:16>>;
bad({utf16, little}) -> <<16#DC00:16/little>>;
bad(utf32) -> <<16#D800:32>>;
bad({utf32, little}) -> <<16#D800:32/little>>.

char(utf8, C) -> <<C/utf8>>;
char(latin1, C) -> <<C>>;
char(utf16, C) -> <<C/utf16>>;
char({utf16, little}, C) -> <<C/utf16-little>>;
char(utf32, C) -> <<C/utf32>>;
char({utf32, little}, C) -> <<C/utf32-little>>.

%% ---- generated input: the same for a seed wherever it runs

generated(Seed) ->
    put(rand, Seed * 7919 + 17),
    In = pick([utf8, utf8, latin1, utf16, {utf16, little}, utf32, {utf32, little}]),
    {In, case rand(12) of 0 -> piece(In); _ -> list(In, 3) end}.

rand(N) ->
    X = (get(rand) * 1103515245 + 12345) band 16#7FFFFFFF,
    put(rand, X),
    (X bsr 12) rem N.

pick(L) -> nth(rand(length(L)), L).
nth(0, [X | _]) -> X;
nth(N, [_ | T]) -> nth(N - 1, T).

list(In, Depth) ->
    case rand(9) of
        0 -> [];
        1 -> [piece(In) | case rand(3) of 0 -> piece(In); _ -> [] end];
        2 when Depth > 0 -> [list(In, Depth - 1) | list(In, Depth)];
        3 -> [integer() | list(In, Depth)];
        4 -> cut(In, Depth);
        5 -> cut(In, Depth);
        _ -> [piece(In) | list(In, Depth)]
    end.

%% A character over up to four binaries, at any depth.
cut(In, Depth) ->
    B = char(In, pick([$a, 16#E5, 16#20AC, 16#1F4A9])),
    cut_bytes(In, B, Depth).

cut_bytes(In, <<>>, Depth) -> list(In, Depth);
cut_bytes(In, B, Depth) ->
    N = 1 + rand(byte_size(B)),
    <<Now:N/binary, More/binary>> = B,
    Tail = cut_bytes(In, More, Depth),
    case rand(8) of
        0 -> [[Now] | Tail];
        1 -> [Now, [], <<>>, Tail];
        2 -> [Now, Tail];
        3 when More =/= <<>> -> [Now | More];
        _ -> [Now | Tail]
    end.

integer() ->
    case rand(16) of
        0 -> 16#110000;
        1 -> 16#D800 + rand(2048);
        2 -> -1 - rand(300);
        3 -> 1 bsl 64;
        4 -> 256 + rand(1000);
        _ -> rand(256)
    end.

piece(In) ->
    case rand(24) of
        0 -> pick([foo, <<1:1>>, 1.5, {}]);
        1 -> <<>>;
        2 -> bad(In);
        N when N < 7 -> list_to_binary([rand(256) || _ <- lists_seq(1, 1 + rand(5))]);
        N when N < 10 -> B = chars(In), binary_part(B, 0, rand(byte_size(B) + 1));
        N when N < 13 -> B = chars(In), K = rand(byte_size(B) + 1), binary_part(B, K, byte_size(B) - K);
        _ -> chars(In)
    end.

chars(In) -> list_to_binary([char(In, pick([$a, $b, $c, 16#E5, 16#20AC, 16#1F4A9])) || _ <- lists_seq(1, 1 + rand(4))]).

%% ---- printing: ASCII only, and long data by its length and hash

short(T) when is_binary(T), byte_size(T) > 24 -> {binary, byte_size(T), erlang:phash2(T)};
short([H | T] = L) ->
    try length(L) of
        N when N > 40 -> {list, N, erlang:phash2(L)};
        _ -> [short(H) | short(T)]
    catch
        error:_ -> [short(H) | short(T)]
    end;
short({A, B, C}) -> {A, short(B), short(C)};
short(T) -> T.

text(T) when is_atom(T) -> atom_to_list(T);
text(T) when is_integer(T) -> integer_to_list(T);
text(T) when is_float(T) -> "float";
text(T) when is_binary(T) -> "<<" ++ commas(binary_to_list(T)) ++ ">>";
text(T) when is_bitstring(T) -> "bits";
text([]) -> "[]";
text([H | T]) -> "[" ++ text(H) ++ tail(T);
text(T) -> "{" ++ commas(tuple_to_list(T)) ++ "}".

tail([]) -> "]";
tail([H | T]) -> "," ++ text(H) ++ tail(T);
tail(T) -> "|" ++ text(T) ++ "]".

commas([]) -> "";
commas([X]) -> text(X);
commas([X | T]) -> text(X) ++ "," ++ commas(T).

lists_seq(A, B) when A > B -> [];
lists_seq(A, B) -> [A | lists_seq(A + 1, B)].
