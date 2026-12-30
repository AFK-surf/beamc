%% Track 10A: `Prim`s with more than 16 operands (V4 `split_wide_ops` chains them through fresh
%% values) in a function the oracle allocates registers for.
-module(wide_ops).
-export([main/0, main/1, w/1]).
main(_) -> main().
main() ->
    B = w(<<"ab">>),
    io:put_chars([integer_to_list(byte_size(B)), " ", integer_to_list(lists:sum(binary_to_list(B))), "\n"]).
w(A) ->
    {ok, V1} = id(A), {ok, V2} = id(V1), {ok, V3} = id(V2), {ok, V4} = id(V3),
    {ok, V5} = id(V4), {ok, V6} = id(V5), {ok, V7} = id(V6), {ok, V8} = id(V7),
    {ok, V9} = id(V8), {ok, V10} = id(V9), {ok, V11} = id(V10), {ok, V12} = id(V11),
    {ok, V13} = id(V12), {ok, V14} = id(V13), {ok, V15} = id(V14), {ok, V16} = id(V15),
    {ok, V17} = id(V16), {ok, V18} = id(V17), {ok, V19} = id(V18), {ok, V20} = id(V19),
    <<V1/binary, V2/binary, V3/binary, V4/binary, V5/binary, V6/binary, V7/binary, V8/binary,
      V9/binary, V10/binary, V11/binary, V12/binary, V13/binary, V14/binary, V15/binary,
      V16/binary, V17/binary, V18/binary, V19/binary, V20/binary, "!">>.
id(X) -> {ok, <<X/binary, "c">>}.
