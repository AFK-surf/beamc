"""Negative control of hv_probe's `.event` rows: a trace clause added to an arm of a trusted conjunct, or
taken out of one, leaves the conjunct's `.event` assertion without a valid verdict, so `--check` fails.
The Lean text is changed in memory. No gdb, no Lean: `python3 tools/machev-probe/test_hv_events.py`."""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hv_probe  # noqa: E402

READ = hv_probe.read
CLAUSE = "tr = [] ∧ w₁ = s.proc.world ∧ "


def unjudged(old=None, new=None):
    """The assertions of MachEv.lean without a valid verdict when `old` (found once) reads `new`."""
    def read(rel):
        lines = READ(rel)
        if old is None or rel != hv_probe.MACHEV:
            return lines
        text = "\n".join(lines)
        assert text.count(old) == 1, "%d of %r" % (text.count(old), old)
        return text.replace(old, new).split("\n")
    hv_probe.read = read
    try:
        return [rid for rid, _, text in hv_probe.assertions()
                if rid not in hv_probe.VERDICTS or not text.startswith(hv_probe.VERDICTS[rid][0])]
    finally:
        hv_probe.read = READ


BADFUN = "      | _ => %ss'.m.regs arch.retReg = 0 ∧\n          ExcOf arch abi prog s' ⟨.error, .tuple [.atom atomBadfun, fv], .nil⟩"
LEGACY = "      | .fn (.legacy _) _ => "


def main():
    assert unjudged() == [], unjudged()
    for name, old, new in (("a clause added to an arm", LEGACY + "False", LEGACY + CLAUSE + "False"),
                           ("a clause taken out of an arm", BADFUN % CLAUSE, BADFUN % "")):
        got = unjudged(old, new)
        assert got == ["RowSem.applyFun.5.event"], "%s: %s" % (name, got)
    print("test_hv_events: a trace clause added to an arm or taken out of one loses its verdict")


if __name__ == "__main__":
    main()
