import json
import unittest
from unittest.mock import patch

from cra.followup import get_tokens, settings
from cra.providers import FLASH, deepseek
from cra.tasks import ROOT, extract


class EffortTest(unittest.TestCase):
    def test_all_requests(self):
        for model in [FLASH, "deepseek-v4-pro"]:
            response = {
                "model": model,
                "usage": {"prompt_tokens": 100, "completion_tokens": 199},
                "choices": [{"message": {"content": "ok"}, "finish_reason": "stop"}],
            }
            for label in ["test/H/example/0", "test/R/example/1", "skills/new/0"]:
                with (
                    patch("cra.providers.account"),
                    patch("cra.providers.request", return_value=response) as req,
                ):
                    deepseek("example", label, model=model)
                    payload = req.call_args.args[1]
                    self.assertEqual(payload["thinking"], {"type": "enabled"})
                    self.assertEqual(payload["reasoning_effort"], "high")
                    self.assertEqual(payload["max_tokens"], 393216)

    def test_legacy_and_new_are_distinct(self):
        self.assertEqual(settings("P"), [("off", 3072), ("low", 12288)])
        for arm in "HRI":
            self.assertEqual(settings(arm), [("high", 24576)] * 2)
        self.assertEqual(
            get_tokens(
                {
                    "arm": "H",
                    "round": 0,
                    "usage": {"completion_tokens_details": {"reasoning_tokens": 350}},
                }
            ),
            350,
        )
        self.assertEqual(
            get_tokens(
                {"arm": "L", "round": 0, "usage": {"reasoning_output_tokens": 708}}
            ),
            708,
        )
        self.assertIsNone(get_tokens({"arm": "L", "round": 0, "timeout": True}))

    def test_proof_split(self):
        t = extract("dev", "crypto/PRP.eca", "DBounder_card")
        self.assertEqual(t.suffix.strip().splitlines()[-2:], ["end RP_RF.", "end RP."])

    def test_design_if_present(self):
        design = ROOT / "reports/followup/next-split.json"
        if not design.exists():
            self.skipTest("Rebuild local pool first")
        data = json.loads(design.read_text())["pools"]
        used = set()
        for sp, rows in data.items():
            names = {r["source"] for r in rows}
            self.assertFalse(used & names)
            used.update(names)
            for r in rows:
                src = r["source"].removeprefix("easycrypt-src/theories/")
                self.assertEqual(extract(sp, src, r["name"]).fingerprint, r["hash"])
        for n in [8, 32, 128]:
            self.assertEqual(len(data["dev"][:n]), n)
            self.assertEqual(sum(r["program"] for r in data["dev"][:n]), n * 3 // 8)
