"""Extract fixed proof obligations. Only statements are sent to either endpoint."""

import hashlib
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / ".work/shannon"
REV = "64e52ca2e4fcea046eb5f04c6c05ec42eea1cc7b"
SPLITS = {
    "train": {
        "crypto/AdvAbsVal.ec": "Neg_A Neg_A_Pr Neg_A_Pr_minus abs_val",
        "query_counting/OracleBounds.ec": "CountO_fL CountO_fC CountO_fC_E CountO_O",
    },
    "val": {
        "distributions/DMap.ec": "sample_r sample",
        "PRG.ec": "FfL PsampleprgL",
        "WhileSample.ec": "Sample_lossless",
        "distributions/DProd.ec": "sample_sample2",
    },
    "test": {
        "PIR.ec": "sxor2_cons PIR_correct PIR_secure1 PIR_secure2 PIR_secuity_s_byequiv",
        "crypto/ROM.eca": "LRO_init_ll LRO_o_ll LRO_initE LRO_oE LRO_o_notinE LRO_o_inE",
        "Pedersen.ec": "pedersen_correctness hi_ll fakecommit_half phi_hi pedersen_perfect_hiding",
        "SchnorrPK.ec": "schnorr_proof_of_knowledge_completeness_ll schnorr_proof_of_knowledge_completeness schnorr_proof_of_knowledge_shvzk",
        "Dice4_6.ec": "prD4 D4_Sample D6_Sample",
        "crypto/GlobalHybrid.ec": "hybrid_gen hybrid_simp",
        "elgamal.ec": "cpa_ddh0 ddh1_gb Gb_half conclusion",
    },
}


def sha(s):
    return hashlib.sha256(s.encode()).hexdigest()


def clean(s):
    while "(*" in s:
        old = s
        s = re.sub(r"\(\*(?:(?!\(\*|\*\)).)*\*\)", " ", s, flags=re.DOTALL)
        if s == old:
            raise ValueError("unclosed comment")
    return re.sub(r"\n\s*\n+", "\n", s).strip()


@dataclass(frozen=True)
class Task:
    split: str
    name: str
    source: str
    prefix: str
    suffix: str
    reference: str
    goal: str

    @property
    def prompt(self):
        # No earlier proof bodies, later statements, or target solution.
        return re.sub(r"\bproof\..*?\bqed\.", "", self.prefix, flags=re.DOTALL).strip()

    @property
    def fingerprint(self):
        return sha(self.prefix + "\nproof.\n<HOLE>\nqed.\n" + self.suffix)

    def render(self, body):
        return self.prefix + "\nproof.\n" + body + "\nqed.\n" + self.suffix


def extract(split, src, name):
    rel = ("easycrypt-src/theories/" if "/" in src else "eval/examples/") + src
    srcfile = SRC / rel
    s = clean(srcfile.read_text())
    t = re.search(
        r"(?m)^\s*(?:local +)?(?:lemma|equiv|hoare|phoare)\s+"
        + re.escape(name)
        + r"(?=[ :(\n])",
        s,
    )
    if not t:
        raise ValueError(name)
    p = re.search(r"\bproof\.([\s\S]*?)\bqed\.", s[t.start() :])
    if not p:
        raise ValueError(name)
    prefix = s[: t.start() + p.start()].rstrip()
    goal = prefix[t.start() :].strip()
    if re.search(r"\b(?:admit|abort|sorry)\b", prefix) or not goal.endswith("."):
        raise ValueError(name)
    stack = []
    for m in re.finditer(
        r"(?m)^\s*(?:(?:abstract )?theory +(\w+)|section(?: +([\w']+))?|(end) +[^.]+)\.",
        prefix,
    ):
        line = m.group(0).strip()
        if m[3]:
            stack.pop()
        elif m[1]:
            stack.append("end " + m[1] + ".")
        else:
            stack.append("end " + line)
    return Task(
        split, name, rel, prefix, "\n".join(reversed(stack)) + "\n", p[1].strip(), goal
    )


def tasks(split):
    if (
        subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=SRC, text=True
        ).strip()
        != REV
    ):
        raise RuntimeError("unexpected Shannon checkout")
    return [
        extract(split, f, n)
        for f, names in SPLITS[split].items()
        for n in names.split()
    ]
