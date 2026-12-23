import json
import unittest

from cra.__main__ import goal, strategy
from cra.api_transfer import generate
from cra.library import OUT, extract, materials
from cra.library_test import arm, make
from cra.prompt import build
from cra.tasks import ROOT, sha
from cra.teacher_api import OUT as API
from cra.teacher_api import prompt


class HybridTests(unittest.TestCase):
    def test_teacher_is_frozen(self):
        frozen = json.loads((API / "frozen.json").read_text())
        self.assertEqual(sha(prompt()), frozen["prompt_hash"])
        self.assertEqual(frozen["effort"], "high")
        marker = "SMOKE_MARKER_TEST"
        self.assertIn(marker, generate(0, marker).prompt)
        self.assertNotIn(marker, prompt() + frozen["guide"])

    def test_proof_library_is_gated(self):
        pack = json.loads((OUT / "frozen.json").read_text())
        self.assertEqual(sha((OUT / "plan.md").read_text()), pack["plan"])
        for src, material in zip(pack["sources"], materials(), strict=True):
            self.assertEqual(src["material"], sha(material))
            pool = dict(extract(material))
            current = {i for i, a in enumerate(pack["initial"]) if a["ok"]}
            good = {}
            for h in src["history"]:
                hits = {i for i, a in enumerate(h["outcomes"]) if a["ok"]}
                self.assertEqual(h["promoted"], h["checked"] and hits > current)
                if h["promoted"]:
                    good[h["name"]] = pool[h["name"]]
                    current = hits
            self.assertEqual(good, src["library"])
        self.assertFalse(
            list(extract("lemma leak (x : word) : x = x. proof. admit. qed."))
        )

    def test_paired_targets(self):
        pack = json.loads((OUT / "frozen.json").read_text())
        hints = materials()
        for i in range(4):
            base = make(i, "marker")
            for k in range(4):
                t, s = arm(base, k, pack, hints)
                self.assertEqual(t.goal, base.goal)
                self.assertEqual(
                    t.prefix.split("type keytype.")[1],
                    base.prefix.split("type keytype.")[1],
                )
                self.assertEqual(s, hints[k // 2])
                self.assertNotIn("proof.", t.prompt)
                self.assertNotIn("marker", s)
                self.assertIn("marker", build(t, s))
                if k % 2 == 0:
                    self.assertEqual(t, base)
                else:
                    for name in pack["sources"][k // 2]["library"]:
                        self.assertIn(f"lemma {name} ", t.prompt)

    def test_public_cli_reuses_the_scored_strategy(self):
        base = goal(ROOT / "examples/AdaptiveShares.goal")
        pack = json.loads((OUT / "frozen.json").read_text())
        hints = materials()
        for k, mode in enumerate(("raw", "raw-library", "teacher", "teacher-library")):
            t, s, name = strategy(base, mode)
            self.assertEqual((t, s), arm(base, k, pack, hints))
            self.assertEqual(name, mode)
        with self.assertRaises(ValueError):
            strategy(goal(ROOT / "examples/AdaptiveView.goal"), "teacher-library")
