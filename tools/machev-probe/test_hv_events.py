"""Negative control of hv_probe's `.event` rows: a trace or world clause added to an arm of a trusted
conjunct, changed or taken out, leaves the conjunct's `.event` assertion without a valid verdict, so `--check` fails.
The Lean text is changed in memory. No gdb, no Lean: `python3 tools/machev-probe/test_hv_events.py`."""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hv_probe  # noqa: E402

READ = hv_probe.read
CLAUSE = "tr = [] ∧ w₁ = s.proc.world ∧ "


def unjudged(old=None, new=None):
    """The assertions of MachEv.lean without a valid verdict, and the verdicts without an assertion, when
    `old` (found once) reads `new`."""
    def read(rel):
        lines = READ(rel)
        if old is None or rel != hv_probe.MACHEV:
            return lines
        text = "\n".join(lines)
        assert text.count(old) == 1, "%d of %r" % (text.count(old), old)
        return text.replace(old, new).split("\n")
    hv_probe.read = read
    try:
        rows = hv_probe.assertions()
        return [rid for rid, _, text in rows
                if rid not in hv_probe.VERDICTS or not text.startswith(hv_probe.VERDICTS[rid][0])] + \
            sorted(hv_probe.VERDICTS.keys() - {r[0] for r in rows})
    finally:
        hv_probe.read = READ


BADFUN = "      | _ => %ss'.m.regs arch.retReg = 0 ∧\n          ExcOf arch abi prog s' ⟨.error, .tuple [.atom atomBadfun, fv], .nil⟩"
LEGACY = "      | .fn (.legacy _) _ => "


def main():
    assert unjudged() == [], unjudged()
    for name, old, new in (("a clause added to an arm", LEGACY + "False", LEGACY + CLAUSE + "False"),
                           ("a clause taken out of an arm", BADFUN % CLAUSE, BADFUN % ""),
                           ("the world clause alone taken out", BADFUN % CLAUSE, BADFUN % "tr = [] ∧ "),
                           ("another event in an arm", BADFUN % CLAUSE, BADFUN % CLAUSE.replace("[]", "[.evYield]"))):
        got = unjudged(old, new)
        assert got == ["RowSem.applyFun.5.event"], "%s: %s" % (name, got)
    # the only clause of a conjunct: its `.event` assertion goes, and the verdict is left over
    peek = "tr = [] ∧ s'.proc.pendingExit = s.proc.pendingExit"
    got = unjudged(peek, "s'.proc.pendingExit = s.proc.pendingExit")
    assert got == ["RowSem.recvPeek.4.event"], got
    # a clause that speaks of the world through an oracle's answer (`look`, `expired`)
    for old, new in (("later = [] ∧ w₁ = w ∧", "later = [] ∧"),
                     ("duration.any (runtime.expired w₁ s.proc.pid) = true then", "duration.isSome = true then")):
        got = unjudged(old, new)
        assert got == ["RowSem.recvWait.2.event"], "%s: %s" % (old, got)
    # an oracle's equation that sets the event and the world (`resolveMfa`'s builtin arm)
    oracle = "runtime.bifStep s.proc.world (prog.modAtom s.func) modAtom funAtom vals = (outcome, w₁, tr) ∧\n      match outcome with\n      | .returned v => s'.m.regs arch.retReg = prog.xret"
    got = unjudged(oracle, oracle.replace("(outcome, w₁, tr)", "(outcome, w₁, tr')"))
    assert got == ["resolveMfa.3.then.event"], got
    # a clause written in a way `.event` does not find: a probed text that holds one is refused
    for text, left in (("x = (outcome, tr)", True), ("tr = evs", True), ("s'.proc.world = w₁", True), ("p = (g (y), w₁, tr)", True),
                       ("tr = [] ∧ w₁ = s.proc.world ∧ a = b", False), ("resolveMfa arch abi prog runtime exportOf s tr w₁ s' m f arity", False),
                       ("runtime.Fetches s.proc.pid s.proc.world msgs exit w₁", False), ("runtime.Fetches p w msgs exit w₁ ∧ a = b", True)):
        assert hv_probe.unread_event(text) == left, text
    print("test_hv_events: a trace or world clause added to an arm, changed or taken out loses its verdict")


if __name__ == "__main__":
    main()
