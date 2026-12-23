"""Rust `{:?}` output of beamc-core values as the JSON Lean's `ToJson` prints for the extracted types, and
the first difference of two such values (`orch-diff.py`, `image-diff.py`)."""
import glob, json, os, re

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
TOKEN = re.compile(r'\s*(?:(-?\d+)|([A-Za-z_]\w*)|"((?:[^"\\]|\\.)*)"|([\[\](){},:]))')
ESCAPES = {"n": "\n", "r": "\r", "t": "\t", "0": "\0", "\\": "\\", '"': '"', "'": "'"}


def struct_names():
    """The struct names of beamc-core: `{:?}` prints a struct and an enum variant alike. A name that is both
    is read as the variant, which is what the compared values hold, but for `encode::verify::Step`. (Read
    the wrong way, a value differs from Lean's.)"""
    structs, variants = set(), set()
    for p in glob.glob(os.path.join(ROOT, "crates/beamc-core/src/**/*.rs"), recursive=True):
        src = re.sub(r"//[^\n]*", "", open(p).read())
        structs.update(re.findall(r"^\s*(?:pub(?:\([a-z]+\))? )?struct (\w+)", src, re.M))
        structs.update(re.findall(r"^\s*table_record!\((\w+),", src, re.M))
        for body in re.findall(r"^( *)(?:pub(?:\([a-z]+\))? )?enum \w+[^{;]*\{\n(.*?)^\1\}", src, re.M | re.S):
            variants.update(re.findall(rf"^{body[0]}    ([A-Z]\w*)", body[1], re.M))
    return structs - (variants - {"Step"})


def parse(text, structs):
    """A derived `{:?}` value as Lean's `ToJson` prints the extracted type's: a struct is an object, a
    newtype its content, a variant its name or {name: argument or [arguments]}, a tuple nested pairs."""
    pos = 0

    def take():
        nonlocal pos
        m = TOKEN.match(text, pos)
        if not m:
            raise ValueError(f"unreadable at {pos}: {text[pos:pos + 60]!r}")
        pos = m.end()
        return m

    def peek():
        m = TOKEN.match(text, pos)
        return m.group(4) if m else None

    def items(close, named=False):
        out = []
        while peek() != close:
            key = None
            if named:
                key = take().group(2)
                take()  # ':'
            out.append((key, value()) if named else value())
            if peek() == ",":
                take()
        take()
        return out

    def pairs(vs):
        return vs[0] if len(vs) == 1 else [vs[0], pairs(vs[1:])]

    def value():
        number, name, string, mark = take().groups()
        if number is not None:
            return int(number)
        if string is not None:
            return re.sub(r"\\(u\{([0-9a-f]+)\}|.)", lambda m: chr(int(m.group(2), 16)) if m.group(2) else ESCAPES[m.group(1)], string)
        if mark == "[":
            return items("]")
        if mark == "(":
            vs = items(")")
            return pairs(vs) if vs else None
        if mark is not None:
            raise ValueError(f"unexpected {mark!r} at {pos}")
        if name in ("true", "false"):
            return name == "true"
        if name == "None":
            return None
        if peek() == "(":
            take()
            vs = items(")")
            if name == "Some" or name in structs:
                return pairs(vs)
            return {name: vs[0] if len(vs) == 1 else vs}
        if peek() == "{":
            take()
            fields = items("}", named=True)
            if name in structs:
                return dict(fields)
            return {name: fields[0][1] if len(fields) == 1 else [v for _, v in fields]}
        return name

    v = value()
    if text[pos:].strip():
        raise ValueError(f"trailing text at {pos}")
    return v


def where(a, b, path=""):
    """The first place two JSON values differ, or None."""
    if type(a) is not type(b):
        return f"{path}: {json.dumps(a)[:80]} / {json.dumps(b)[:80]}"
    if isinstance(a, dict):
        if a.keys() != b.keys():
            return f"{path}: fields {sorted(a)} / {sorted(b)}"
        return next((w for k in a if (w := where(a[k], b[k], f"{path}.{k}"))), None)
    if isinstance(a, list):
        if len(a) != len(b):
            return f"{path}: {len(a)} / {len(b)} elements"
        return next((w for i, (x, y) in enumerate(zip(a, b)) if (w := where(x, y, f"{path}[{i}]"))), None)
    return None if a == b else f"{path}: {json.dumps(a)[:80]} / {json.dumps(b)[:80]}"
