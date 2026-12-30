#!/usr/bin/env python3
"""Three-way merge of the scoreboard data by entry id (git merge driver `jsonl-id`).

proofs/scoreboard/*.jsonl holds one entry per line, each with an id (the rules of
proofs/scripts/top_obligations.py: the first element of an array line, a `list` token, the one value
of a `scalar` file). A text merge sees lines, not entries: two
edits of neighbouring entries become one hunk, which `union` resolves by keeping both sides (the
old line comes back next to the new one: a repeated id) and an ordinary merge reports as a conflict.
This driver merges entry by entry instead:
  - an entry changed on one side only takes that side;
  - entries added on either side are all kept, in their order (ours before theirs where both
    append after the same entry); one id added on both sides must be the same line;
  - one id changed differently on the two sides, or deleted on one side and changed on the other,
    is a conflict;
  - a commented-out entry (`# ["ID", ...]`, a switch-gate row) is an entry with that id too, so
    two sides adding different gate rows merge, and uncommenting one is a change of that entry;
  - the other lines (comments, `#kind`, blank lines) are kept as they are: if both
    sides changed them differently, that is a conflict.
On a conflict (or a file it cannot read) it leaves an ordinary text merge with conflict markers in
the file and exits 1, so git reports the conflict. A clone without the driver configured falls
back to the ordinary text merge; top_obligations.py still fails on a repeated id.

Install in a clone (copies this script under .git, so branches that predate it merge the same):
    python3 proofs/scripts/jsonl-id-merge.py --install
Run by git as:  jsonl-id-merge.py BASE OURS THEIRS PATH   (%O %A %B %P; the result goes to OURS)
"""
import json
import os
import shutil
import subprocess
import sys

DRIVER = "jsonl-id"


class Conflict(Exception):
    pass


def commented_entry_key(line):
    """The id of a commented-out entry (`# ["ID", ...]`, a switch-gate row), else None."""
    if not line.startswith("# ["):
        return None
    try:
        v = json.loads(line[2:])
    except ValueError:
        return None
    if isinstance(v, list) and v and isinstance(v[0], str):
        return v[0]
    return None


def entry_key(line, scalar):
    """The id of the entry on `line`, or None for a line that is not an entry."""
    if line.startswith("#"):
        return None if scalar else commented_entry_key(line)
    if not line.strip():
        return None
    try:
        v = json.loads(line)
    except ValueError:
        raise Conflict("not JSON: %r" % line[:80])
    if scalar:
        return "<scalar>"
    if isinstance(v, list) and v and isinstance(v[0], str):
        return v[0]
    if isinstance(v, str):
        return v
    raise Conflict("no id: %r" % line[:80])


def parse(lines):
    """[(key, line)] with keys ('e', id) for entries and ('o', line, k) for the k-th copy of another line."""
    scalar = any(l.split()[1:] == ["scalar"] for l in lines if l.startswith("#kind "))
    out, seen, other = [], set(), {}
    for line in lines:
        eid = entry_key(line, scalar)
        if eid is None:
            k = other.get(line, 0)
            other[line] = k + 1
            out.append((("o", line, k), line))
        else:
            if eid in seen:
                raise Conflict("id %r repeats" % eid)
            seen.add(eid)
            out.append((("e", eid), line))
    return out


def merge_lines(base, ours, theirs):
    B, O, T = parse(base), parse(ours), parse(theirs)
    others = [[l for k, l in v if k[0] == "o"] for v in (B, O, T)]
    if others[1] != others[0] and others[2] != others[0] and others[1] != others[2]:
        raise Conflict("both sides changed the lines that are not entries")
    want_others = others[2] if others[1] == others[0] else others[1]
    b, o, t = dict(B), dict(O), dict(T)
    value = {}
    for key in set(b) | set(o) | set(t):
        vb, vo, vt = b.get(key), o.get(key), t.get(key)
        if vo == vt:
            v = vo
        elif vo == vb:
            v = vt
        elif vt == vb:
            v = vo
        else:
            raise Conflict("%s: %s" % ("changed on both sides" if None not in (vb, vo, vt) else
                                       "added differently on both sides" if vb is None else
                                       "deleted on one side, changed on the other", key[1]))
        if v is not None:
            value[key] = v
    # Order: ours, then each entry only theirs added, after the nearest entry before it in theirs
    # that is already placed, past the entries only ours added there.
    seq = [k for k, _ in O if k in value]
    for i, (key, _) in enumerate(T):
        if key not in value or key in seq:
            continue
        pos = 0
        for prev, _ in reversed(T[:i]):
            if prev in seq:
                pos = seq.index(prev) + 1
                break
        while pos < len(seq) and seq[pos] not in b and seq[pos] not in t:
            pos += 1
        seq.insert(pos, key)
    out = [value[k] for k in seq]
    if [l for k, l in zip(seq, out) if k[0] == "o"] != want_others:
        raise Conflict("cannot place the lines that are not entries")
    return out


def read(path):
    with open(path, encoding="utf-8") as f:
        text = f.read()
    return text.splitlines(), text.endswith("\n") or not text


def main(argv):
    if argv[1:] == ["--install"]:
        top = subprocess.check_output(["git", "rev-parse", "--path-format=absolute", "--git-common-dir"], text=True).strip()
        dest = os.path.join(top, "jsonl-id-merge.py")
        shutil.copyfile(os.path.abspath(__file__), dest)
        subprocess.check_call(["git", "config", "merge.%s.name" % DRIVER, "scoreboard jsonl: three-way merge by entry id"])
        subprocess.check_call(["git", "config", "merge.%s.driver" % DRIVER, "python3 '%s' %%O %%A %%B %%P" % dest])
        print("installed merge driver %s -> %s" % (DRIVER, dest))
        return 0
    if len(argv) != 5:
        sys.exit(__doc__)
    base_f, ours_f, theirs_f, path = argv[1:]
    try:
        (base, _), (ours, nl_o), (theirs, nl_t) = read(base_f), read(ours_f), read(theirs_f)
        out = merge_lines(base, ours, theirs)
    except (Conflict, UnicodeDecodeError) as e:
        sys.stderr.write("%s: %s: %s; leaving a text merge with conflict markers\n" % (DRIVER, path, e))
        subprocess.call(["git", "merge-file", "-L", "ours", "-L", "base", "-L", "theirs", ours_f, base_f, theirs_f])
        return 1
    with open(ours_f, "w", encoding="utf-8") as f:
        f.write("\n".join(out) + ("\n" if out and (nl_o or nl_t) else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
