#!/usr/bin/env python3
"""Compile the proof project and check every exported theorem's axiom report."""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import time
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "verification"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MATHLIB_REVISION = "0df444a360eaa60ab8c11dca51a86af692955474"
MODULES = [
    "FiniteMomentRank",
    "FiniteMomentKernel",
    "FiniteMomentRecovery",
    "FiniteMomentWeights",
    "FiniteMomentIdentification",
    "ProofContract",
]


def run(args: list[str], log_name: str) -> subprocess.CompletedProcess[str]:
    process = subprocess.run(args, cwd=ROOT, text=True, capture_output=True)
    (OUT / log_name).write_text(process.stdout + process.stderr)
    if process.returncode:
        raise RuntimeError(f"{args!r} failed; see verification/{log_name}")
    return process


def main() -> None:
    start = time.monotonic()
    OUT.mkdir(exist_ok=True)
    version = run(["lake", "env", "lean", "--version"], "lean-version.log").stdout.strip()
    if "version 4.33.1" not in version:
        raise RuntimeError(f"Unexpected Lean version: {version}")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    if mathlib["rev"] != MATHLIB_REVISION:
        raise RuntimeError("Mathlib revision differs from the verified pin")

    run(["lake", "build"], "build.log")
    audit = run(["lake", "env", "lean", "Audit.lean"], "axioms.log").stdout
    reports: dict[str, list[str]] = {}
    for match in re.finditer(
        r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        audit,
    ):
        names = [s.strip() for s in (match.group(2) or "").split(",") if s.strip()]
        forbidden = set(names) - ALLOWED_AXIOMS
        if forbidden:
            raise RuntimeError(f"Forbidden axioms in {match.group(1)}: {sorted(forbidden)}")
        reports[match.group(1)] = names
    expected = re.findall(r"^#print axioms\s+(\S+)", (ROOT / "Audit.lean").read_text(), re.M)
    if set(reports) != set(expected):
        raise RuntimeError("The axiom report does not exactly cover the requested declarations")
    if not expected:
        raise RuntimeError("The audit must cover at least one theorem")

    sources = {}
    for name in MODULES:
        path = ROOT / f"{name}.lean"
        data = path.read_bytes()
        sources[path.name] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
    result = {
        "status": "VERIFIED",
        "verification": "Lean kernel compilation and complete declared axiom audit",
        "external_platform_submission": False,
        "utc_time": datetime.now(timezone.utc).isoformat(),
        "elapsed_seconds": round(time.monotonic() - start, 3),
        "lean": version,
        "mathlib_revision": MATHLIB_REVISION,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "theorem_count": len(reports),
        "axioms": reports,
        "sources": sources,
    }
    (OUT / "result.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ["status", "theorem_count", "elapsed_seconds"]}))


if __name__ == "__main__":
    main()
