"""Erlang source for each prim key: the source form that OTP 29 compiles to the BEAM
instruction the frontend lowers to that `Prim` (checked against `erlc -S` by EXPECT).

Each clause returns `{values, [..]}`; exceptions propagate to the driver.
Guard-context prims return the atom true/false for the branch OTP takes.
"""

# prim key -> (function clauses with `P` as the function name, instruction that must appear;
# a tuple lists alternatives, a list lists instructions that must all appear)
SIMPLE = {
    "add": ("P([A, B]) -> {values, [A + B]}.", "{gc_bif,'+'"),
    "sub": ("P([A, B]) -> {values, [A - B]}.", "{gc_bif,'-'"),
    "mul": ("P([A, B]) -> {values, [A * B]}.", "{gc_bif,'*'"),
    "intDiv": ("P([A, B]) -> {values, [A div B]}.", "{gc_bif,'div'"),
    "intRem": ("P([A, B]) -> {values, [A rem B]}.", "{gc_bif,'rem'"),
    "cmp lt": ("P([A, B]) when A < B -> {values, [true]};\nP([_, _]) -> {values, [false]}.", ("{test,is_lt", "{test,is_ge")),
    "cmp ge": ("P([A, B]) when A >= B -> {values, [true]};\nP([_, _]) -> {values, [false]}.", ("{test,is_ge", "{test,is_lt")),
    "cmp eq": ("P([A, B]) when A == B -> {values, [true]};\nP([_, _]) -> {values, [false]}.", ("{test,is_eq,", "{test,is_ne,")),
    "cmp ne": ("P([A, B]) when A /= B -> {values, [true]};\nP([_, _]) -> {values, [false]}.", ("{test,is_ne,", "{test,is_eq,")),
    "cmp neExact": ("P([A, B]) when A =/= B -> {values, [true]};\nP([_, _]) -> {values, [false]}.",
                    ("{test,is_ne_exact,", "{test,is_eq_exact,")),
    "exact": ("P([A, B]) when A =:= B -> {values, [true]};\nP([_, _]) -> {values, [false]}.",
              ("{test,is_eq_exact,", "{test,is_ne_exact,")),
    "isFloat": ("P([A]) when is_float(A) -> {values, [true]};\nP([_]) -> {values, [false]}.",
                "{test,is_float,"),
    # `fconv` converts the unknown operand; multiplying by an opaque 1.0 is exact.
    "floatFromTerm": ("P([A]) -> One = sfcases_id(1.0), {values, [A * One]}.", "{fconv,"),
}


MAXN = 4  # largest operand count generated for variadic prims


def _vars(p, n):
    return [f"{p}{i}" for i in range(1, n + 1)]


def _variadic(name, body):
    """One clause per operand count; body(n) -> (pattern list, expression)."""
    out = []
    for n in range(0, MAXN + 1):
        pat, expr = body(n)
        out.append(f"{name}([{', '.join(pat)}]) -> {expr}")
    return ";\n".join(out) + "."


def _seg(tok, v, s):
    parts = tok.split(":")
    kind = parts[0]
    if kind in ("integer", "float"):
        unit, endian, hint = parts[1], parts[2], parts[3]
        if hint == "default":  # OTP passes the literal default size (8 or 64) as the operand
            return f"{v}/{kind}-{endian}", [v, "_"]
        return f"{v}:{s}/{kind}-unit:{unit}-{endian}", [v, s]
    if kind == "binary":
        unit, hint = parts[1], parts[2]
        if hint == "all":
            return (f"{v}/binary" if unit == "8" else f"{v}/bits"), [v, "_"]
        return f"{v}:{s}/binary-unit:{unit}", [v, s]
    if kind == "append":
        return f"{v}/bits", [v]
    if kind == "utf8":
        return f"{v}/utf8", [v]
    if kind in ("utf16", "utf32"):
        return f"{v}/{kind}-{parts[1]}", [v]
    if kind == "string":
        return '"' + "".join(f"\\x{{{b:x}}}" for b in bytes.fromhex(parts[1])) + '"', []
    raise KeyError(tok)


def _match_cmd(tok, i):
    parts = tok.split(":")
    v, s = f"X{i}", f"S{i}"
    if parts[0] == "int":
        return f"{v}:{s}/integer-unit:{parts[1]}-{parts[2]}-{parts[3]}", [s], [v]
    if parts[0] == "bin":
        return f"{v}:{s}/binary-unit:{parts[1]}", [s], [v]
    if parts[0] == "skip":
        return f"_:{s}/binary-unit:{parts[1]}", [s], []
    if parts[0] == "tail":
        return f"{v}/bits", [], [v]
    if parts[0] in ("utf8", "utf16", "utf32"):
        flags = "" if parts[0] == "utf8" else f"-{parts[1]}"
        return f"{v}/{parts[0]}{flags}", [], [v]
    if parts[0] == "skiputf8":
        return "_/utf8", [], []
    if parts[0] == "float":
        return f"{v}:{s}/float-unit:{parts[1]}-{parts[2]}", [s], [v]
    if parts[0] == "binall":  # final segment with the literal size all
        return (f"{v}/binary" if parts[1] == "8" else f"{v}/bits"), [], [v]
    if parts[0] == "ensure":  # the end of a pattern without a tail segment
        return None, [], []
    raise KeyError(tok)


# CoreSSA internal-representation prims, compared with the Erlang operation they refine.
# Raw operands decode to the integer/float they box; no instruction to check.
INTERNAL = {
    "checkedI64 add": "P([A, B]) -> {values, [A + B]}.",
    "checkedI64 sub": "P([A, B]) -> {values, [A - B]}.",
    "checkedI64 mul": "P([A, B]) -> {values, [A * B]}.",
    "intDivRaw": "P([A, B]) -> {values, [A div B]}.",
    "intRemRaw": "P([A, B]) -> {values, [A rem B]}.",
    "cmpI64Lt": "P([A, B]) when A < B -> {values, [true]};\nP(_) -> {values, [false]}.",
    "cmpI64LtTerm": "P([A, B]) when A < B -> {values, [true]};\nP(_) -> {values, [false]}.",
    "cmpI64Eq": "P([A, B]) when A =:= B -> {values, [true]};\nP(_) -> {values, [false]}.",
    "cmpI64EqTerm": "P([A, B]) when A =:= B -> {values, [true]};\nP(_) -> {values, [false]}.",
    "boxI64": "P([A]) -> {values, [A]}.",
    "unboxI64": "P([A]) -> {values, [A]}.",
    "floatBox": "P([A]) -> {values, [A]}.",
    "floatUnbox": "P([A]) -> {values, [A]}.",
    "floatLoad": "P([A]) -> {values, [A]}.",
    "floatNegate": "P([A]) when is_float(A) -> {values, [-A]}.",
}
for _op, _sym in (("add", "+"), ("sub", "-"), ("mul", "*"), ("div", "/")):
    INTERNAL[f"floatArith {_op}"] = (
        f"P([A, B]) when is_float(A), is_float(B) -> {{values, [A {_sym} B]}}.")


def clauses(key, name):
    if key in INTERNAL:
        return INTERNAL[key].replace("P(", f"{name}("), "{"
    if key in SIMPLE:
        src, expect = SIMPLE[key]
        return src.replace("P(", f"{name}("), expect
    toks = key.split(" ")
    head = toks[0]
    if head == "tupleGet":
        i = int(toks[1])
        cls = []
        for n in range(i + 1, 7):
            pat = ", ".join("X" if j == i else "_" for j in range(n))
            cls.append(f"{name}([{{{pat}}}]) -> {{values, [X]}}")
        return ";\n".join(cls) + ".", "{get_tuple_element,"
    if head == "consHead":
        return f"{name}([[H | _]]) -> {{values, [H]}}.", ("{get_hd,", "{get_list,")
    if head == "consTail":
        return f"{name}([[_ | T]]) -> {{values, [T]}}.", ("{get_tl,", "{get_list,")
    if head == "makeTuple":
        return _variadic(name, lambda n: (_vars("A", n), "{values, [{" + ", ".join(_vars("A", n)) + "}]}")), \
            "{put_tuple2,"
    if head in ("putMapAssoc", "putMapExact"):
        op = "=>" if head == "putMapAssoc" else ":="
        out = []
        for p in range(0, 4):
            ks, vs = _vars("K", p), _vars("V", p)
            pat = ["M"] + [x for kv in zip(ks, vs) for x in kv]
            upd = ", ".join(f"{k} {op} {v}" for k, v in zip(ks, vs))
            out.append(f"{name}([{', '.join(pat)}]) -> {{values, [M#{{{upd}}}]}}")
        src = ";\n".join(out) + "."
        return src, ("{put_map_assoc," if head == "putMapAssoc" else "{put_map_exact,")
    if head in ("getMapElements", "hasMapFields"):
        def body(n):
            ks = _vars("K", n)
            vs = _vars("V", n)
            if head == "getMapElements":
                pat = "#{" + ", ".join(f"{k} := {v}" for k, v in zip(ks, vs)) + "}"
                return ["M"] + ks, f"case M of {pat} -> {{values, [{', '.join(vs)}]}}; _ -> {{values, [nomatch]}} end"
            pat = "#{" + ", ".join(f"{k} := _" for k in ks) + "}"
            return ["M"] + ks, f"case M of {pat} -> {{values, [true]}}; _ -> {{values, [false]}} end"
        src = _variadic(name, body)
        # Clause 0 (no keys) is the `is_map` test the frontend lowers to the same prim; the
        # other clauses must use the keyed instruction. A list means all must appear.
        return src, (["{get_map_elements,", "{test,is_map,"] if head == "getMapElements"
                     else ["{test,has_map_fields,", "{test,is_map,"])
    if head == "bsCreateBin":
        segs, pat = [], []
        for i, tok in enumerate(toks[1:]):
            seg, used = _seg(tok, f"V{i}", f"S{i}")
            segs.append(seg)
            pat += used
        # A binary of string segments alone is a literal; there is no instruction to check.
        expect = "{bs_create_bin," if pat else "{move,{literal,"
        return f"{name}([{', '.join(pat)}]) -> {{values, [<<{', '.join(segs)}>>]}}.", expect
    if head == "bsMatch":
        segs, sizes, outs = [], [], []
        for i, tok in enumerate(toks[1:]):
            seg, s, o = _match_cmd(tok, i)
            if seg is not None:
                segs.append(seg)
            sizes += s
            outs += o
        return (f"{name}([B{''.join(', ' + s for s in sizes)}]) -> case B of <<{', '.join(segs)}>> -> "
                f"{{values, [{', '.join(outs)}]}}; _ -> {{values, [nomatch]}} end.",
                ("{bs_match,", "bs_start_match"))
    if head == "typeTest":
        t = toks[1].split(":")
        guard = {"integer": "is_integer(A)", "float": "is_float(A)", "number": "is_number(A)",
                 "pid": "is_pid(A)", "reference": "is_reference(A)", "port": "is_port(A)",
                 "binary": "is_binary(A)", "list": "is_list(A)", "function": "is_function(A)",
                 "boolean": "is_boolean(A)", "bitstring": "is_bitstring(A)", "atom": "is_atom(A)",
                 "tuple": "is_tuple(A)", "map": "is_map(A)"}
        if t[0] in guard:
            src = f"{name}([A]) when {guard[t[0]]} -> {{values, [true]}};\n{name}(_) -> {{values, [false]}}."
        elif t[0] == "functionArity":
            src = f"{name}([A, N]) when is_function(A, N) -> {{values, [true]}};\n{name}(_) -> {{values, [false]}}."
        elif t[0] == "nil":
            src = f"{name}([[]]) -> {{values, [true]}};\n{name}(_) -> {{values, [false]}}."
        elif t[0] == "nonEmptyList":
            src = f"{name}([[_ | _]]) -> {{values, [true]}};\n{name}(_) -> {{values, [false]}}."
        elif t[0] == "taggedTuple":
            n, tag = int(t[1]), t[2]
            pat = ", ".join([f"'{tag}'"] + ["_"] * (n - 1))
            src = f"{name}([{{{pat}}}]) -> {{values, [true]}};\n{name}(_) -> {{values, [false]}}."
        else:
            raise KeyError(key)
        return src, "{test,"
    if head == "getRecordField":
        ref, field = toks[1].split(":"), toks[2]
        acc = {"any": "_", "local": ref[-1], "remote": ":".join(ref[1:])}[ref[0]]
        return f"{name}([R]) -> {{values, [R#{acc}.{field}]}}.", "{bif,get_record_field,"
    if head in ("putRecordNew", "putRecordUpd", "updateNativeRecord"):
        if head == "updateNativeRecord":
            rec, fields = "_", toks[1:]
        else:
            mod, rname = toks[1].split(":")
            rec, fields = (rname if mod == "sfcases" else f"{mod}:{rname}"), toks[2:]
        vs = _vars("V", len(fields))
        body = ", ".join(f"{f} = {v}" for f, v in zip(fields, vs))
        if head == "putRecordNew":
            return f"{name}([{', '.join(vs)}]) -> {{values, [#{rec}{{{body}}}]}}.", "{put_record,"
        return f"{name}([R{''.join(', ' + v for v in vs)}]) -> {{values, [R#{rec}{{{body}}}]}}.", "{put_record,"
    if head == "getRecordElements":
        fields = toks[1:]
        vs = _vars("X", len(fields))
        pat = ", ".join(f"{f} = {v}" for f, v in zip(fields, vs))
        return (f"{name}([R]) -> case R of #pt{{{pat}}} -> {{values, [{', '.join(vs)}]}}; "
                f"_ -> {{values, [nomatch]}} end.", "{get_record_elements,")
    if head == "tupleSet":
        i = int(toks[1])
        return f"{name}([T, V]) -> {{values, [setelement({i + 1}, T, V)]}}.", "{"
    if head == "bif":
        # Oracle BIFs (lowered to `.callBif`): the spec gives them no semantics; only OTP
        # and beamc are compared. Body position compiles to `bif`/`gc_bif`/`call_ext`.
        fn, n = toks[1], int(toks[2])
        vs = _vars("A", n)
        return f"{name}([{', '.join(vs)}]) -> {{values, [erlang:'{fn}'({', '.join(vs)})]}}.", ""
    if head == "guard":
        fn, n = toks[1], int(toks[2])
        vs = _vars("A", n)
        return (f"{name}([{', '.join(vs)}]) when {fn}({', '.join(vs)}) -> {{values, [true]}};\n"
                f"{name}(_) -> {{values, [false]}}."), "{test,"
    raise KeyError(key)


def module(keys):
    out = ["-module(sfcases).", "-export([run/2]).", "-compile([nowarn_unused_vars, nowarn_unused_function]).",
           # Native record layouts that SpecFuzz/Main.lean mirrors (`recordLayouts`).
           "-export_record([pt]).", "-record #pt{x, y = 0}.", "-record #hid{a = 1}.",
           "sfcases_id(X) -> X."]
    expects = {}
    for i, key in enumerate(keys):
        src, expect = clauses(key, f"p{i}")
        out.append(src)
        expects[i] = expect
    out.append("run(K, Args) ->\n    case K of\n" +
               ";\n".join(f"        {i} -> p{i}(Args)" for i in range(len(keys))) + "\n    end.")
    return "\n".join(out) + "\n", expects
