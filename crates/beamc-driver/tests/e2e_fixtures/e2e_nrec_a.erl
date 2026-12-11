-module(e2e_nrec_a).
-export([mk_pt/2, mk_pub/0, local_get_y/1, ext_get_pt_x/1, ext_get_pub_a/1,
         any_get_x/1, upd_x/1, is_local_pt/1, match_any_x/1, match_ext_pub/1]).
-export_record([pub]).
-record #pt{x, y}.
-record #pub{a = 1}.

mk_pt(X, Y) -> #pt{x = X, y = Y}.
mk_pub() -> #pub{}.
local_get_y(R) -> R#pt.y.
ext_get_pt_x(R) -> R#e2e_nrec_a:pt.x.
ext_get_pub_a(R) -> R#e2e_nrec_a:pub.a.
any_get_x(R) -> R#_.x.
upd_x(R) -> R#pt{x = 9}.
is_local_pt(#pt{}) -> true;
is_local_pt(_) -> false.
match_any_x(#_{x = X}) -> {x, X};
match_any_x(_) -> nomatch.
match_ext_pub(#e2e_nrec_a:pub{a = A}) -> {a, A};
match_ext_pub(_) -> nomatch.
