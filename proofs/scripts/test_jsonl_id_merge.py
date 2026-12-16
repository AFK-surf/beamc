#!/usr/bin/env python3
"""Tests of proofs/scripts/jsonl-id-merge.py:  python3 proofs/scripts/test_jsonl_id_merge.py"""
import importlib.util
import os
import subprocess
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("jsonl_id_merge", os.path.join(HERE, "jsonl-id-merge.py"))
sbmerge = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sbmerge)

J = "proofs/scoreboard/TCB.jsonl"
HEAD = ["# comment", "#kind list tuple"]
BASE = HEAD + ['["A", "a"]', '["B", "b"]', '["C", "c"]', '["D", "d"]']


def merge(base, ours, theirs):
    return sbmerge.merge_lines(base, ours, theirs)


def edit(lines, old, new):
    return [new if l == old else l for l in lines]


class Merge(unittest.TestCase):
    def test_adjacent_edits(self):
        # #1131 x #1175: neighbouring entries edited on the two sides (one hunk for a text merge).
        ours = edit(BASE, '["B", "b"]', '["B", "b2"]')
        theirs = edit(BASE, '["C", "c"]', '["C", "c3"]')
        self.assertEqual(merge(BASE, ours, theirs), HEAD + ['["A", "a"]', '["B", "b2"]', '["C", "c3"]', '["D", "d"]'])

    def test_same_id_conflict(self):
        ours = edit(BASE, '["B", "b"]', '["B", "x"]')
        theirs = edit(BASE, '["B", "b"]', '["B", "y"]')
        with self.assertRaises(sbmerge.Conflict):
            merge(BASE, ours, theirs)

    def test_same_edit_both_sides(self):
        ours = edit(BASE, '["B", "b"]', '["B", "x"]')
        self.assertEqual(merge(BASE, ours, list(ours)), ours)

    def test_both_append(self):
        ours = BASE + ['["E", "e"]', '["F", "f"]']
        theirs = BASE + ['["G", "g"]']
        self.assertEqual(merge(BASE, ours, theirs), BASE + ['["E", "e"]', '["F", "f"]', '["G", "g"]'])

    def test_both_insert_in_middle(self):
        ours = BASE[:3] + ['["B1", "o"]'] + BASE[3:]
        theirs = BASE[:4] + ['["C1", "t"]'] + BASE[4:]
        self.assertEqual(merge(BASE, ours, theirs),
                         HEAD + ['["A", "a"]', '["B1", "o"]', '["B", "b"]', '["C1", "t"]', '["C", "c"]', '["D", "d"]'])

    def test_same_id_added_differently(self):
        with self.assertRaises(sbmerge.Conflict):
            merge(BASE, BASE + ['["E", "1"]'], BASE + ['["E", "2"]'])

    def test_delete_vs_edit(self):
        ours = [l for l in BASE if l != '["C", "c"]']
        theirs = edit(BASE, '["C", "c"]', '["C", "c3"]')
        with self.assertRaises(sbmerge.Conflict):
            merge(BASE, ours, theirs)
        with self.assertRaises(sbmerge.Conflict):
            merge(BASE, theirs, ours)

    def test_delete_next_to_edit(self):
        ours = [l for l in BASE if l != '["C", "c"]']
        theirs = edit(BASE, '["B", "b"]', '["B", "b2"]')
        self.assertEqual(merge(BASE, ours, theirs), HEAD + ['["A", "a"]', '["B", "b2"]', '["D", "d"]'])

    def test_comments(self):
        ours = ["# new comment"] + BASE[1:]
        theirs = edit(BASE, '["D", "d"]', '["D", "d4"]')
        self.assertEqual(merge(BASE, ours, theirs), ["# new comment"] + BASE[1:5] + ['["D", "d4"]'])
        with self.assertRaises(sbmerge.Conflict):
            merge(BASE, ours, ["# other comment"] + BASE[1:])
        kind_o = [BASE[0], "#kind dict"] + BASE[2:]
        kind_t = [BASE[0], "#kind list keyed"] + BASE[2:]
        with self.assertRaises(sbmerge.Conflict):
            merge(BASE, kind_o, kind_t)

    def test_commented_entries_added_both_sides(self):
        # #1551 / #1730: each side adds a different switch-gate row (`# [...]`) at the end.
        gate = BASE + ["# --- switch-gate ---", '# ["G1", "g1"]']
        ours = gate + ['# ["G2", "g2"]']
        theirs = gate + ['# ["G3", "g3"]']
        self.assertEqual(merge(gate, ours, theirs), gate + ['# ["G2", "g2"]', '# ["G3", "g3"]'])

    def test_commented_entry_same_id_conflict(self):
        gate = BASE + ['# ["G1", "g1"]']
        with self.assertRaises(sbmerge.Conflict):
            merge(gate, edit(gate, '# ["G1", "g1"]', '# ["G1", "x"]'), edit(gate, '# ["G1", "g1"]', '# ["G1", "y"]'))
        # uncommenting the row on one side is a change of that entry, merged with an edit elsewhere
        ours = edit(gate, '# ["G1", "g1"]', '["G1", "g1"]')
        theirs = edit(gate, '["A", "a"]', '["A", "a2"]')
        self.assertEqual(merge(gate, ours, theirs), edit(ours, '["A", "a"]', '["A", "a2"]'))

    def test_repeated_id_input(self):
        with self.assertRaises(sbmerge.Conflict):
            merge(BASE, BASE + ['["A", "again"]'], BASE)

    def test_scalar(self):
        base = ["#kind scalar", '"v1"']
        with self.assertRaises(sbmerge.Conflict):
            merge(base, ["#kind scalar", '"v2"'], ["#kind scalar", '"v3"'])
        self.assertEqual(merge(base, ["#kind scalar", '"v2"'], base), ["#kind scalar", '"v2"'])


class Git(unittest.TestCase):
    """The driver as git runs it: installed with --install, applied through .gitattributes."""

    def git(self, *args):
        return subprocess.run(["git", "-C", self.d] + list(args), check=True, capture_output=True, text=True).stdout

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.d = self.tmp.name
        env = {"GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@example.com",
               "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.com"}
        os.environ.update(env)
        self.git("init", "-q", "-b", "main")
        os.makedirs(os.path.join(self.d, "proofs/scoreboard"))
        self.write(".gitattributes", "proofs/scoreboard/*.jsonl merge=jsonl-id\n")
        self.write(J, "\n".join(BASE) + "\n")
        self.git("add", "-A")
        self.git("commit", "-qm", "base")
        subprocess.run(["python3", os.path.join(HERE, "jsonl-id-merge.py"), "--install"],
                       cwd=self.d, check=True, capture_output=True)

    def tearDown(self):
        self.tmp.cleanup()

    def write(self, path, text):
        with open(os.path.join(self.d, path), "w") as f:
            f.write(text)

    def branch(self, name, lines):
        self.git("checkout", "-q", "-b", name, "main")
        self.write(J, "\n".join(lines) + "\n")
        self.git("commit", "-qam", name)

    def test_adjacent_edits_rebase(self):
        self.branch("x", edit(BASE, '["B", "b"]', '["B", "b2"]'))
        self.branch("y", edit(BASE, '["C", "c"]', '["C", "c3"]'))
        self.git("rebase", "-q", "x")
        with open(os.path.join(self.d, J)) as f:
            self.assertEqual(f.read().splitlines(), HEAD + ['["A", "a"]', '["B", "b2"]', '["C", "c3"]', '["D", "d"]'])

    def test_conflict_leaves_markers(self):
        self.branch("x", edit(BASE, '["B", "b"]', '["B", "x"]'))
        self.branch("y", edit(BASE, '["B", "b"]', '["B", "y"]'))
        r = subprocess.run(["git", "-C", self.d, "merge", "-q", "x"], capture_output=True, text=True)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn(J, self.git("diff", "--name-only", "--diff-filter=U"))
        with open(os.path.join(self.d, J)) as f:
            self.assertIn("<<<<<<<", f.read())


if __name__ == "__main__":
    unittest.main()
