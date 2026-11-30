%% Track 7B: real l4h-sandbox control-plane modules (Gleam 1.19 `erlang-shipment`, OTP 29)
%% plus the Track 6D runtime BIFs, run natively by a beamc-compiled executable. Expected
%% output = OTP 29.1.2 `erl -noshell -s e2e_l4h main -s init stop` on the same `.beam`s.
-module(e2e_l4h).
-export([main/0]).

main() ->
    %% sbx@labels (gleam@list, gleam@string, gleam_stdlib, string, unicode_util).
    erlang:display([ 'sbx@labels':valid(L) || L <- [<<"gpu">>, <<"x86_64">>, <<"Bad">>, <<"">>,
                                                    <<"a-b.c_d">>, <<"-x">>, <<"héllo"/utf8>>] ]),
    erlang:display('sbx@labels':validate([<<"gpu">>, <<"arm64">>])),
    erlang:display('sbx@labels':validate([<<"x">> || _ <- lists:seq(1, 65)])),
    erlang:display('sbx@labels':matches([<<"gpu">>, <<"arm64">>, <<"eu">>], [<<"eu">>, <<"gpu">>])),
    erlang:display('sbx@labels':matches([<<"gpu">>], [<<"eu">>])),
    %% sbx@github_acl: gleam_json / gleam@dynamic@decode over OTP 29 `json`.
    Acl = <<"{\"repos\":{\"acme/web\":\"write\",\"acme/*\":\"read\"},",
            "\"push_refs\":[\"refs/heads/feat/*\"],\"user\":true,\"graphql\":\"gh\"}">>,
    case 'sbx@github_acl':parse(Acl) of
        {ok, A} ->
            erlang:display(A),
            erlang:display('sbx@github_acl':canonical(A)),
            erlang:display('sbx@github_acl':repo_names(A));
        E -> erlang:display(E)
    end,
    erlang:display('sbx@github_acl':parse(<<"{\"repos\":{\"acme/web\":\"admin\"}}">>)),
    erlang:display('sbx@github_acl':parse(<<"{\"bogus\":1}">>)),
    erlang:display('sbx@github_acl':parse(<<"not json">>)),
    erlang:display([ 'sbx@github_acl':valid_repo(R) || R <- [<<"a/b">>, <<"a/*">>, <<"*/b">>, <<"ab">>] ]),
    %% gleam_stdlib directly.
    erlang:display('gleam@string':split(<<"a,b,,c">>, <<",">>)),
    erlang:display('gleam@list':sort([5, 3, 9, 1], fun 'gleam@int':compare/2)),
    erlang:display('gleam@int':to_base16(48879)),
    erlang:display('gleam@string':uppercase(<<"gleam on beamc">>)),
    %% Map iteration order is unspecified (ERTS orders small-map atom keys by atom index).
    erlang:display(lists:sort('gleam@dict':to_list('gleam@dict':from_list([{b, 2}, {a, 1}])))),
    %% Track 6D runtime BIFs.
    T = ets:new(t, [set, public]),
    true = ets:insert(T, [{k1, 1}, {k2, 2}, {k3, 3}]),
    erlang:display({ets:lookup(T, k2), ets:lookup_element(T, k3, 2), ets:info(T, size)}),
    ets:delete(T, k1),
    erlang:display(lists:sort(ets:tab2list(T))),
    persistent_term:put({e2e, cfg}, #{mode => native}),
    erlang:display(persistent_term:get({e2e, cfg})),
    erlang:display(persistent_term:get(missing, default)),
    At = atomics:new(2, []),
    atomics:add(At, 1, 40), atomics:add(At, 1, 2),
    erlang:display({atomics:get(At, 1), atomics:get(At, 2)}),
    C = counters:new(1, []),
    [counters:add(C, 1, I) || I <- lists:seq(1, 100)],
    erlang:display(counters:get(C, 1)),
    erlang:display(binary:split(<<"a:b:c">>, <<":">>, [global])),
    erlang:display({binary:encode_unsigned(65535), binary:part(<<"hello">>, 1, 3),
                    binary:match(<<"abcabc">>, <<"ca">>)}),
    erlang:display({math:pow(2, 10), math:floor(2.7), math:sqrt(16.0)}),
    Chars = unicode:characters_to_list(<<"héllo"/utf8>>),
    erlang:display({length(Chars), Chars =:= [104, 233, 108, 108, 111]}),
    erlang:display(unicode:characters_to_binary([104, 233, 108, 108, 111])),
    Etf = term_to_binary({ok, [1, 2.5, <<"bin">>, #{k => v}], self() =:= self()}),
    erlang:display(binary_to_term(Etf)),
    done.
