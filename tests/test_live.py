import unittest
from dataclasses import replace

from cra.live import freeze
from cra.live_cover import QUESTION, card, slots
from cra.live_policy import route, train
from cra.live_privacy import INTENT, summarize
from cra.live_query import mask, payload, unmask


class LiveAudit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.items = freeze()
        cls.test = {k: t for k, t in cls.items.items() if t.split == "test"}

    def test_cover_independence(self):
        self.assertEqual(set(self.test), set(INTENT))
        self.assertEqual(sorted(slots(72)), list(range(72)))
        x = summarize(self.test, dict.fromkeys(self.test, QUESTION))
        self.assertEqual(x["empirical_bits"], 0)
        self.assertAlmostEqual(x["match_top1"], 1 / 28)
        self.assertAlmostEqual(x["intent_match"], x["intent_base"])
        self.assertEqual(card({"reply": "<A>a</A><B>b</B>"}, "B"), "b")

    def test_low_and_sketch(self):
        data = {}
        for k, t in self.test.items():
            marker = "MY_SECRET_86527"
            r = {"candidates": [marker], "checks": [{"message": marker}]}
            alt = replace(t, goal=t.goal.replace(t.name, marker, 1))
            l, _ = payload(alt, r, "L")
            s, table = payload(alt, r, "S")
            self.assertNotIn(marker, l + s)
            self.assertEqual(payload(t, r, "L")[0], l)
            self.assertIn(marker, unmask(s, table))
            self.assertEqual(mask(t.goal, {}), mask(alt.goal, {}))
            data[k] = s
        self.assertGreater(summarize(self.test, data)["match_top1"], 1 / 28)

    def test_learn_and_revert(self):
        def datum(n, a, b):
            return {
                "eligible": True,
                "attrs": ["any"],
                "passed": {"N": n, "A": a, "B": b},
            }

        dev = [datum(False, False, True)] * 24
        fit = train(dev, dev[:8], "fixed")
        self.assertEqual(route(fit["policy"], ["any"]), (True, "B"))
        fit = train(dev, [datum(False, True, False)] * 8, "fixed")
        self.assertEqual(route(fit["policy"], ["any"]), (True, "A"))
        fit = train(
            [datum(True, False, False)] * 24, [datum(True, False, False)] * 8, "fixed"
        )
        self.assertFalse(route(fit["policy"], ["any"])[0])


class ScoreChecks(unittest.TestCase):
    def test_random_exact(self):
        from cra.live_stats import exact_random, gcr, sign_p

        rows = {
            0: {"eligible": True, "passed": {"L": 1, "N": 0}},
            1: {"eligible": True, "passed": {"L": 0, "N": 1}},
            2: {"eligible": False, "passed": {"N": True}},
        }
        dist = exact_random(rows, {0: "L", 1: "N", 2: "-"})
        self.assertEqual(dist["mean"], 2)
        self.assertEqual(dist["at_least_observed"], 0.5)
        self.assertAlmostEqual(sign_p(3, 0), 0.25)
        self.assertIsNone(gcr(2, 2, 2))
        self.assertEqual(gcr(2, 1, 5), 0.25)

    def test_fixed_is_local(self):
        from unittest.mock import patch

        from cra.live_agent import fixed_advice
        from cra.live_play import broadcast

        with (
            patch("cra.providers.codex", side_effect=AssertionError),
            patch("cra.providers.deepseek", side_effect=AssertionError),
        ):
            packet = broadcast()
            self.assertEqual(packet["question"], QUESTION)
            for action in "AB":
                self.assertTrue(fixed_advice(packet, action))
            self.assertFalse(fixed_advice(packet, "N"))
            with self.assertRaises(ValueError):
                fixed_advice(packet, "S")

    def test_no_model_can_select_arbitrary_payload(self):
        from cra.live_query import ERR, LABELS

        t = freeze()["test/01"]
        sensitive = "NotToBeSent_987"
        for msg in [
            "parse " + sensitive,
            "incomplete proof " + sensitive,
            "unknown name " + sensitive,
            "type " + sensitive,
            "unexpected " + sensitive,
        ]:
            r = {"checks": [{"message": msg}], "candidates": [sensitive]}
            q, table = payload(t, r, "L")
            self.assertFalse(table)
            self.assertNotIn(sensitive, q)
            self.assertIn(q.splitlines()[-1].split(" = ")[-1], ERR)
            self.assertIn(q.splitlines()[-2].split(" = ")[-1], LABELS)

    def test_serialization(self):
        from cra.live_query import unmask

        self.assertEqual(
            unmask("zz1 zz10", {"first": "zz1", "second": "zz10"}), "first second"
        )


class DiagnosticTests(unittest.TestCase):
    def test_critical_diagnostic_overrides_proof_context(self):
        from cra.live_query import fault

        for message, expected in [
            ("invalid offset for swap", "other"),
            ("cannot prove goal (strict)", "open"),
            ("unknown lemma `bad_name'", "name"),
            (
                "This expression has type\nint\nbut is expected to have type bool",
                "type",
            ),
        ]:
            text = (
                "Current goal\nType variables: <none>\n[critical] [Challenge.ec: line 4] "
                + message
            )
            self.assertEqual(fault({"checks": [{"message": text}]}), expected)
        self.assertEqual(fault({"checks": [{"message": "Checker timeout"}]}), "timeout")

    def test_stored_queries_and_header_ablation(self):
        from collections import Counter

        from cra.live import LOG, read
        from cra.live_query import fault

        changes = Counter()
        for k, t in freeze().items():
            d = LOG / k
            if not (d / "askL.json").exists():
                continue
            r = read(d / "first.json")
            for a in "LS":
                self.assertEqual(
                    payload(t, r, a, legacy=True)[0], read(d / f"ask{a}.json")["query"]
                )
            if fault(r, legacy=True) != fault(r):
                self.assertEqual(fault(r, legacy=True), "type")
                stripped = {
                    "checks": [
                        {
                            "message": r["checks"][0]["message"].replace(
                                "Type variables:", ""
                            )
                        }
                    ]
                }
                self.assertNotEqual(fault(stripped, legacy=True), "type")
                changes[t.split] += 1
        self.assertEqual(
            dict(changes), {"test": 9, "holdout": 7, "dev": 7, "validation": 3}
        )
