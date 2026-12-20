# SPDX-License-Identifier: Apache-2.0
"""After lake build, check the exact dependencies of the named declarations."""

import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PERMITTED = {"Classical.choice", "Quot.sound", "propext"}
# Each tuple is sorted. Empty tuples denote declarations with no axioms.
EXPECTED = {
    "SAHierarchy.Palomar.sa4_H3_upper_4_over_11": ('Classical.choice', 'Quot.sound', 'propext'),
    "SAHierarchy.Palomar.sa4_H3_world_record_W12": ('Classical.choice', 'Quot.sound', 'propext'),
    "SAHierarchy.Palomar.sa5_H3_first_certified_window": ('Classical.choice', 'Quot.sound', 'propext'),
    "SAHierarchy.Palomar.sa3_H4_world_record_W12": ('Classical.choice', 'Quot.sound', 'propext'),
    "SAHierarchy.Palomar.sa4_H4_first_certified_window": ('Classical.choice', 'Quot.sound', 'propext'),
    "SAHierarchy.Palomar.sa_world_records_strict_separation": (),
}
TARGETS = (
    "SAHierarchy.Palomar.sa4_H3_upper_4_over_11",
    "SAHierarchy.Palomar.sa4_H3_world_record_W12",
    "SAHierarchy.Palomar.sa5_H3_first_certified_window",
    "SAHierarchy.Palomar.sa3_H4_world_record_W12",
    "SAHierarchy.Palomar.sa4_H4_first_certified_window",
    "SAHierarchy.Palomar.sa_world_records_strict_separation",
)
REPORT = re.compile(
    r"'([A-Za-z0-9_.]+)'\s+(?:depends\s+on\s+axioms:\s*\[([^\]]+)\]"
    r"|does\s+not\s+depend\s+on\s+any\s+axioms)"
)


def verify(text):
    """Reject unknown, missing, repeated or malformed reports, including wrapped lines."""
    seen = set()
    end = 0
    for match in REPORT.finditer(text):
        if text[end:match.start()].strip():
            raise ValueError(f"unexpected output near {text[end:end+100]!r}")
        end = match.end()
        name, deps = match.groups()
        if name not in EXPECTED or name in seen:
            raise ValueError(f"unexpected or repeated declaration {name}")
        actual = tuple(sorted(a.strip() for a in deps.split(","))) if deps else ()
        if set(actual) - PERMITTED or actual != EXPECTED[name]:
            raise ValueError(f"{name} expected {EXPECTED[name]}, got {actual}")
        seen.add(name)
    if text[end:].strip():
        raise ValueError(f"unexpected output near {text[end:end+100]!r}")
    if seen != EXPECTED.keys():
        raise ValueError(f"missing reports for {sorted(EXPECTED.keys() - seen)}")


def main():
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    if sorted(config["theorem_names"]) != sorted(TARGETS) or not set(TARGETS) <= EXPECTED.keys():
        raise ValueError("comparator target list changed")
    if sorted(config["permitted_axioms"]) != sorted(PERMITTED):
        raise ValueError("comparator axiom policy changed")
    source = (ROOT / "VerifyAxioms.lean").read_text(encoding="utf-8")
    commands = re.findall(r"^#print axioms (\S+)", source, re.MULTILINE)
    if sorted(commands) != sorted(EXPECTED):
        raise ValueError("VerifyAxioms.lean declaration list changed")
    run = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "VerifyAxioms.lean"],
        cwd=ROOT, stdout=subprocess.PIPE, encoding="utf-8",
    )
    print(run.stdout, end="")
    run.check_returncode()
    verify(run.stdout)
    print(f"Verified {len(EXPECTED)} exact dependency reports including {len(TARGETS)} comparator targets.")


if __name__ == "__main__":
    main()
