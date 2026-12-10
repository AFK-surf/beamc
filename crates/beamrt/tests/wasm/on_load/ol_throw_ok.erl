%% throw(ok) fails: the exit reason is {{nocatch, ok}, Stack}.
-module(ol_throw_ok).
-on_load(init/0).
init() -> throw(ok).
