%% beamrt side of the BIF differentials (bifrt.py): reads `Key\tIndex\tModHex\tFunHex\tArgs`
%% lines and evaluates each request three ways in a beamc-compiled program:
%%   S  `bifrt_cases:call(Index, Args)`: the remote call written at a call site, its result used
%%      (`{r, Result}`, not a tail call), as compiled code calls it;
%%   T  `bifrt_cases:tail(Index, Args)`: the same call in tail position;
%%   A  `erlang:apply(M, F, Args)` with M and F known only at run time (the ApplyMfa path).
%% Writes `Key\t<form>\tV <term>` or `Key\t<form>\tX <class> <reason>` (sfterm syntax, an integer
%% of more than 100000 bits as `I~[-]<bits>:<low 64 bits>:<top 64 bits>` like ibev.erl), and
%% `Key\t<form>\tW <what>` instead when the call changed the process dictionary or the mailbox.
-module(bifrt).
-export([run_lines/1]).

run_lines(Bin) ->
    [line(L) || L <- binary:split(Bin, <<"\n">>, [global]), L =/= <<>>].

line(L) ->
    [Key, I, M, F, ArgText] = binary:split(L, <<"\t">>, [global]),
    Index = binary_to_integer(I),
    Mod = binary_to_atom(binary:decode_hex(M), utf8),
    Fun = binary_to_atom(binary:decode_hex(F), utf8),
    Args = [sfdrv:dec(A) || A <- binary:split(ArgText, <<" ">>, [global]), A =/= <<>>],
    [form(Key, <<"S">>, fun() -> {r, V} = bifrt_cases:call(Index, Args), V end),
     form(Key, <<"T">>, fun() -> bifrt_cases:tail(Index, Args) end),
     form(Key, <<"A">>, fun() -> erlang:apply(Mod, Fun, Args) end)].

form(Key, Form, Thunk) ->
    R = try Thunk() of
            V -> [<<"V ">>, encv(V)]
        catch
            C:Reason -> [<<"X ">>, atom_to_list(C), $\s, sfdrv:enc(Reason)]
        end,
    Out = case {erlang:get(), erlang:process_info(self(), message_queue_len)} of
              {[], {message_queue_len, 0}} -> R;
              {D, Q} -> erlang:erase(), flush(), [<<"W ">>, io_lib:format("~w", [{lists:sort(D), Q}])]
          end,
    [Key, $\t, Form, $\t, Out, $\n].

flush() -> receive _ -> flush() after 0 -> ok end.

encv(I) when is_integer(I), abs(I) bsr 100000 =/= 0 ->
    A = abs(I), L = bitlen(A, 0),
    ["I~", [$- || I < 0], integer_to_list(L), ":", h64(A band (1 bsl 64 - 1)), ":", h64(A bsr (L - 64))];
encv(V) -> sfdrv:enc(V).
bitlen(0, L) -> L;
bitlen(A, L) when A bsr 4096 =/= 0 -> bitlen(A bsr 4096, L + 4096);
bitlen(A, L) -> bitlen(A bsr 1, L + 1).
h64(X) -> io_lib:format("~16.16.0b", [X]).
