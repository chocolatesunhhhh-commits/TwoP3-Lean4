#!/usr/bin/env python3
"""Download the pinned mathlib cache needed by this project's imports."""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[1]


def mathlib_imports() -> list[str]:
    sources = [PROJECT / "TwoP3Formal.lean", *sorted((PROJECT / "TwoP3Formal").glob("*.lean"))]
    return sorted({
        module
        for path in sources
        for module in re.findall(r"^import\s+(Mathlib(?:\.[A-Za-z0-9_]+)*)\s*$",
                                 path.read_text(encoding="utf-8"), re.MULTILINE)
    })


def main() -> int:
    modules = mathlib_imports()
    if not modules:
        print("FAIL: no mathlib imports found.", file=sys.stderr)
        return 1
    command = ["lake", "exe", "cache", "get", *modules]
    print("Running: " + " ".join(command), flush=True)
    try:
        return subprocess.run(command, cwd=PROJECT, check=False).returncode
    except FileNotFoundError:
        print("FAIL: lake was not found. Install Lean/elan and reopen the terminal.", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
