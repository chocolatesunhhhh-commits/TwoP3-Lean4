#!/usr/bin/env python3
"""Rebuild and audit the formalization with its accepted SPGT input."""
from __future__ import annotations

import hashlib
import re
import subprocess
import sys
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[1]
REPORT = PROJECT / "validation.txt"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SPGT_AXIOM = "TwoP3.accepted_strongPerfectGraph"


def without_comments_and_strings(text: str) -> str:
    out: list[str] = []
    pos = 0
    depth = 0
    in_string = False
    while pos < len(text):
        if depth:
            if text.startswith("/-", pos):
                depth += 1
                pos += 2
            elif text.startswith("-/", pos):
                depth -= 1
                pos += 2
            else:
                out.append("\n" if text[pos] == "\n" else " ")
                pos += 1
        elif in_string:
            if text[pos] == "\\":
                pos += 2
            elif text[pos] == '"':
                in_string = False
                pos += 1
            else:
                pos += 1
        elif text.startswith("/-", pos):
            out.append(" ")
            depth = 1
            pos += 2
        elif text.startswith("--", pos):
            end = text.find("\n", pos)
            pos = len(text) if end == -1 else end
        elif text[pos] == '"':
            out.append(" ")
            in_string = True
            pos += 1
        else:
            out.append(text[pos])
            pos += 1
    return "".join(out)


def main() -> int:
    lines = ["TwoP3 Theorems 1.3 and 1.4 — validation report",
        "SPGT is the one explicitly accepted external mathematical input.",
        "The structural theorem must have no additional mathematical inputs.", ""]
    def finish(code, message):
        lines.append(message)
        REPORT.write_text("\n".join(lines) + "\n", encoding="utf-8")
        print(message, flush=True)
        return code
    sources = [PROJECT / "TwoP3Formal.lean"] + sorted((PROJECT / "TwoP3Formal").glob("*.lean"))
    forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe)\b")
    permitted = "axiom accepted_strongPerfectGraph : StrongPerfectGraphInput"
    declarations = 0
    for path in sources:
        text = without_comments_and_strings(path.read_text(encoding="utf-8"))
        if path.name == "AcceptedSPGT.lean":
            declarations += text.count(permitted)
            text = text.replace(permitted, "")
        match = forbidden.search(text)
        if match:
            return finish(1, f"FAIL: prohibited token {match.group()} in {path.relative_to(PROJECT)}")
    if declarations != 1:
        return finish(1, "FAIL: accepted SPGT declaration does not match the authorized input.")
    lines.append("PASS: no proof placeholders, native_decide, unsafe code, or additional axioms.")
    commands = [["lean", "--version"], ["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"], [sys.executable, "scripts/build_sequential.py"],
        ["lake", "build"], ["lake", "env", "lean", "TwoP3Formal/Audit.lean"]]
    audit = ""
    for command in commands:
        print("Running: " + " ".join(command), flush=True)
        result = subprocess.run(command, cwd=PROJECT, text=True, encoding="utf-8", capture_output=True)
        output = result.stdout + result.stderr
        lines.extend(["", "$ " + " ".join(command), f"Exit code: {result.returncode}", output.rstrip()])
        if result.returncode:
            return finish(result.returncode, "FAIL: build or audit command failed.")
        if command[-1] == "TwoP3Formal/Audit.lean": audit = output
    if "sorryAx" in audit:
        return finish(1, "FAIL: dependency audit contains sorryAx.")
    entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit)
    if not entries: return finish(1, "FAIL: no axiom audit output was found.")
    found = {}
    for theorem, group in entries:
        names = {name.strip() for name in group.split(",") if name.strip()}
        allowed = STANDARD_AXIOMS | ({SPGT_AXIOM} if theorem.startswith("TwoP3.theorem13") else set())
        if names - allowed:
            return finish(1, f"FAIL: unexpected dependencies of {theorem}: {sorted(names - allowed)}")
        found[theorem] = names
    if "TwoP3.theorem14" not in found or "TwoP3.theorem13" not in found:
        return finish(1, "FAIL: audit must check final theorems, not only conditional reductions.")
    if SPGT_AXIOM not in found["TwoP3.theorem13"]:
        return finish(1, "FAIL: main theorem lacks the expected accepted SPGT dependency.")
    lines.extend(["", f"PASS: {len(entries)} theorem dependency audits.",
        "PASS: theorem14 depends only on standard Lean foundations.",
        "PASS: theorem13 uses only standard foundations and the accepted SPGT input.",
        "", "SHA-256 of checked sources/configuration:"])
    for path in sources + [PROJECT / "lean-toolchain", PROJECT / "lakefile.toml", PROJECT / "lake-manifest.json", PROJECT / "scripts/check_project.py", PROJECT / "scripts/build_sequential.py"]:
        lines.append(f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.relative_to(PROJECT)}")
    return finish(0, "PASS: full build, source scan, final theorem checks, and dependency audit.")

if __name__ == "__main__":
    sys.exit(main())
