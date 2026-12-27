%% The cut check on a comparison whose operand is a field of a tuple (`is_field`; inside another tuple, `name_field`) or a literal's address (`is_literal`), and on a
%% decision and a word taken from a comparison in an earlier epoch, with no collection since (`term_cmp_carried`, `word_carried`).
%% Regenerate: erlc +deterministic cv_cut_field.erl (OTP 29).
-module(cv_cut_field).
-export([order/2, lit/1, nest/1]).

order({A, _}, B) when A < B -> a;
order({A, _}, B) when A > B -> b;
order(_, _) -> c.

lit(X) when X < {a, 1} -> a;
lit(_) -> b.

nest({{A, _}, B}) when A < B -> A;
nest({_, B}) -> B.
