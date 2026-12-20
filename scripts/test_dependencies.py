# SPDX-License-Identifier: Apache-2.0
"""Negative controls for the report parser. Run with python3 scripts/test_dependencies.py."""

import subprocess
import unittest
from unittest.mock import patch

import check_dependencies as audit


def line(name, axioms):
    if axioms:
        return f"'{name}' depends on axioms: [" + ",\n ".join(reversed(axioms)) + "]\n"
    return f"'{name}' does not depend on any axioms\n"


class TestDependencies(unittest.TestCase):
    def test_coverage(self):
        lines = [line(n, deps) for n, deps in audit.EXPECTED.items()]
        valid = "".join(lines)
        audit.verify(valid)
        for case in ["", "".join(lines[1:]), valid + lines[0], valid + "garbage",
                     valid + line("Unlisted", []), valid.replace("'", "", 1)]:
            with self.subTest(case=case[:60]), self.assertRaises(ValueError):
                audit.verify(case)

    def test_changed_axioms(self):
        name = next(iter(audit.EXPECTED))
        rest = "".join(line(n, d) for n, d in audit.EXPECTED.items() if n != name)
        for new in ["sorryAx", "Lean.trustCompiler", "Lean.ofReduceBool", "customAxiom"]:
            with self.subTest(axiom=new), self.assertRaises(ValueError):
                audit.verify(rest + line(name, [new]))
        for ds in [("propext", "propext"), () if audit.EXPECTED[name] else ("propext",)]:
            with self.assertRaises(ValueError):
                audit.verify(rest + line(name, ds))

    def test_failed_lean(self):
        valid = "".join(line(n, deps) for n, deps in audit.EXPECTED.items())
        failure = subprocess.CompletedProcess(["lean"], 1, stdout=valid)
        with patch.object(audit.subprocess, "run", return_value=failure), \
                patch("builtins.print"), self.assertRaises(subprocess.CalledProcessError):
            audit.main()


if __name__ == "__main__":
    unittest.main()
