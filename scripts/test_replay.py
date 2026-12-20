# SPDX-License-Identifier: Apache-2.0
"""Run with python3 -B scripts/test_replay.py from the repository root."""
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import verify_six_kernels as v


def completed(message, rc=1, stderr=""):
    return subprocess.CompletedProcess(["lean"], rc, message, stderr)


REJECTION = ("<stdin>:2:15: error: Tactic `decide` proved that the proposition\n  "
             + v.FALSE + "\nis false\n")


class Controls(unittest.TestCase):
    def test_exact_rejection(self):
        v.check_rejection(completed(REJECTION))
        for bad in [completed(REJECTION, 0), completed(REJECTION, 2),
                    completed("unknown module"), completed("syntax error"),
                    completed(REJECTION.replace(v.FALSE, "0 > 1")),
                    completed(REJECTION + "unrelated error"), completed(REJECTION, stderr="warning"),
                    completed(REJECTION.replace("<stdin>:2:", "<stdin>:1:"))]:
            with self.subTest(case=bad), self.assertRaises(RuntimeError):
                v.check_rejection(bad)

    def test_positive_is_required(self):
        with patch.object(v.subprocess, "run", return_value=completed("missing import")) as run:
            with self.assertRaises(RuntimeError):
                v.check_controls()
            self.assertEqual(run.call_count, 1)

    def test_source_screen(self):
        code = v.code_only('def a := "sorry" /- outer /- admit -/ inner -/ by sorry -- unsafe')
        self.assertIn("by sorry", code)
        self.assertNotIn("admit", code)
        self.assertNotIn("unsafe", code)
        with self.assertRaises(ValueError):
            v.code_only("/- unclosed")

    def test_header_is_unique(self):
        s = "theorem test : True := by trivial\n"
        self.assertEqual(v.header(s, "test"), "theorem test : True")
        with self.assertRaises(ValueError):
            v.header(s + s, "test")
        with self.assertRaises(ValueError):
            v.header(s, "tes")

    def test_missing_tool_cannot_reuse_success(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(v, "OUT", Path(tmp)):
            record = Path(tmp) / "replay.json"
            record.write_text('{"passed":true}', encoding="utf-8")
            with patch.object(v, "check_sources"), patch.object(v.subprocess, "run", side_effect=FileNotFoundError):
                with self.assertRaises(FileNotFoundError):
                    v.replay("extended", False)
            self.assertIn('"passed": false', record.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
