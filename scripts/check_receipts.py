#!/usr/bin/env python3
"""Fail closed on partial replays, missing audit declarations and TeX diagnostics."""
# James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675
import json
from pathlib import Path
import re
import sys


def require(condition, label):
    if not condition:
        raise SystemExit(f"Check failed: {label}")
    print("OK ", label)


logs = Path(sys.argv[1])
lean = Path("lean")
files = [lean / "Pair.lean", *sorted((lean / "Pair").glob("*.lean"))]
modules = [str(f.relative_to(lean).with_suffix("")).replace("/", ".") for f in files]
require(len(files) == 16, "16 proof modules")
sources = files + [lean / f"{name}.lean" for name in
                   ("Audit", "PalomarChallenge", "PalomarSolution")]
require(all(not f.is_symlink() and f.read_text().splitlines()[0] == "module"
            and len(f.read_text().splitlines()) <= 10000 for f in sources),
        "19 regular Lean files with module headers and at most 10000 lines")
forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|PalomarChallenge)\b")
require(not any(forbidden.search(f.read_text()) for f in sources
                if f.stem != "PalomarChallenge"), "proof and solution source scan")
require(sorted((logs / "replay.log").read_text().splitlines()) ==
        sorted("replaying " + name for name in modules), "complete leanchecker replay")
names = ["pairExtensionLinear", "pairExtensionHarmonic", "decompositionLinear",
         "decompositionHarmonic", "noDecomposition", "optimalOrder"]
axioms = ["propext", "Classical.choice", "Quot.sound"]
lines = []
for i, name in enumerate(names):
    path = "PairExtension." + ("Partite." if i >= 2 else "") + name
    lines.append(f"'{path}' depends on axioms: [{', '.join(axioms)}]")
require((logs / "axioms.log").read_text().splitlines() == lines,
        "all six axiom sets equal the standard triple")
cfg = json.loads((lean / "comparator.json").read_text())
require(cfg["theorem_names"] == ["PalomarPair." + n for n in names] and
        sorted(cfg["permitted_axioms"]) == sorted(axioms) and
        cfg["challenge_module"] == "PalomarChallenge" and
        cfg["solution_module"] == "PalomarSolution" and cfg["definition_names"] == [],
        "Comparator targets and axiom list")
for module in ("PalomarChallenge", "PalomarSolution"):
    src = (lean / (module + ".lean")).read_text()
    require(re.findall(r"^theorem (\w+)", src, re.M) == names, module + " signatures present")
require(len(re.findall(r"^  by sorry$", (lean / "PalomarChallenge.lean").read_text(),
                       re.M)) == 6, "six isolated specification stubs")
texlog = (logs / "paper.log").read_text()
require(not re.search(r"(?im)(?:warning:|error:|^!|(?:over|under)full \\[hv]box|"
                      r"missing character:|undefined references|undefined citations)", texlog),
        "TeX log free of warnings, errors, missing characters and bad boxes")
require("11 pages," in texlog and Path("paper/paper.pdf").read_bytes().startswith(b"%PDF-"),
        "eleven-page manuscript built")
comparator = logs / "comparator.log"
if comparator.exists():
    out = comparator.read_text()
    require("Lean default kernel accepts the solution" in out
            and out.rstrip().endswith("Your solution is okay!"), "Lake Comparator verdict")
    notices = [x for x in out.splitlines() if re.match(r"(?i)\s*(warning|error):", x)]
    require(all(x == "WARNING: Sandbox disabled, this run is not trustworthy." for x in notices),
            "no Comparator diagnostic beyond the sandbox notice")
