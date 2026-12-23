import re

HEADER = """You are completing one public EasyCrypt r2026.10 cryptography proof.
No tools, files, internet or external sources. Previous lemmas in the context are available as stated.
Supply up to 3 distinct complete alternative tactic scripts for the LAST statement only.
Each alternative must be enclosed in <proof>...</proof>. No prose. Write only tactics inside each block,
ending in a period, without proof. or qed. No admits, comments, pragmas, imports or declarations.
Z3 and CVC5 are available. Prioritize your strongest solution first.
"""


def build(t, skill="", feedback=""):
    return (
        HEADER
        + ("Practical strategy notes:\n" + skill + "\n" if skill else "")
        + "EasyCrypt context:\n"
        + t.prompt
        + (
            "\nPrevious failed candidates with checker diagnostics. Repair the proof:\n"
            + feedback
            if feedback
            else ""
        )
    )


def bodies(s):
    choices = re.findall(r"<proof>(.*?)</proof>", s, re.DOTALL)
    if not choices:
        choices = re.findall(r"```(?:easycrypt|ec)?\s*(.*?)```", s, re.DOTALL) or [s]
    return [
        re.sub(r"(?i)^proof\.\s*|\s*qed\.$", "", x.strip()).strip() for x in choices[:3]
    ]
