import json
import unittest

from cra.__main__ import goal
from cra.case import distance
from cra.checker import check, compile_ec, valid
from cra.evolve import first
from cra.prompt import bodies
from cra.tasks import ROOT, SPLITS, tasks


class Contracts(unittest.TestCase):
    def test_guard(self):
        for bad in [
            "admit.",
            "admitted.",
            "abort.",
            "exit.",
            "undo 1.",
            "pragma nocheck.",
            "qed. axiom fake: false.",
            "(*",
            "by admit.",
            "Fail trivial.",
            "prover quorum=0.",
            "",
            "x\x00.",
        ]:
            self.assertFalse(valid(bad), bad)
        self.assertTrue(valid("by proc; wp; auto."))

    def test_parser(self):
        self.assertEqual(
            bodies("<proof>proof. by auto. qed.</proof><proof>trivial.</proof>"),
            ["by auto.", "trivial."],
        )
        self.assertEqual(len(bodies("<proof>by auto.</proof>" * 7)), 3)

    def test_slots(self):
        bad = {"round": 0, "candidates": [""], "checks": [{"ok": False}]}
        good = {"round": 1, "candidates": ["ok"], "checks": [{"ok": True}]}
        self.assertEqual(first([bad, good]), (4, "ok"))
        with self.assertRaises(RuntimeError):
            first([bad])

    def test_frozen_prompts(self):
        locked = json.loads((ROOT / "protocol.json").read_text())["eligible"]
        seen = set()
        for s in SPLITS:
            files = set()
            for t in tasks(s):
                self.assertEqual(t.fingerprint, locked[t.name])
                self.assertTrue(t.prompt.endswith(t.goal))
                self.assertNotIn("qed.", t.prompt)
                self.assertNotIn("proof.", t.prompt)
                files.add(t.source)
            self.assertFalse(seen & files)
            seen |= files

    def test_replay(self):
        t = tasks("train")[0]
        self.assertTrue(check(t, t.reference, True)["ok"])
        self.assertFalse(check(t, "trivial.", True)["ok"])
        self.assertFalse(compile_ec("lemma cannot : false. proof. trivial. qed.")[0])

    def test_case(self):
        t = goal(ROOT / "examples/AdaptiveView.goal")
        self.assertFalse(compile_ec(t.render(""))[0])
        self.assertTrue(
            compile_ec((ROOT / "examples/AdaptiveShares.ec").read_text(), replay=True)[
                0
            ]
        )
        self.assertEqual(distance(6, False), 0)
        self.assertEqual(distance(6, True), 0.5)
