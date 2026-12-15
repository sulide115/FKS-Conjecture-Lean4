"""Verify the v1 supplement and reproduce the arithmetic transcript using Python 3.9+."""
import difflib
import hashlib
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent / "supplement"
MANIFEST = "2a78aad518a8d2469637ddbd587bc7297eb0c627abea46da8f75acf2d26d5221"


def check_manifest(folder, digest, count):
    report = folder / "SHA256SUMS.txt"
    if report.is_symlink() or hashlib.sha256(report.read_bytes()).hexdigest() != digest:
        raise ValueError(f"Checksum list changed: {report}")
    entries = {}
    for line in report.read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([a-f0-9]{64})  ([A-Za-z0-9_-]+(?:/[A-Za-z0-9_-]+)?(?:\.[A-Za-z0-9]+)?)", line)
        if not match or match[2] in entries:
            raise ValueError(f"Invalid or duplicate entry: {line!r}")
        expected, name = match.groups()
        path = folder / name
        if path.is_symlink() or path.parent.is_symlink():
            raise ValueError(f"Unexpected symbolic link: {name}")
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"Content changed: {name}")
        entries[name] = expected
    if len(entries) != count:
        raise ValueError(f"Expected {count} entries, got {len(entries)}")
    print(f"OK   {report.relative_to(ROOT.parent)} ({len(entries)} entries)")
    return entries


def main():
    if sys.version_info < (3, 9):
        raise SystemExit("Python 3.9 or newer is required.")
    outer = check_manifest(ROOT, MANIFEST, 57)
    check_manifest(ROOT / "Lean4", outer["Lean4/SHA256SUMS.txt"], 50)
    work = ROOT / "Arithmetic"
    output = []
    for name in ("check_polynomials.py", "check_newton.py", "check_table.py"):
        run = subprocess.run(
            [sys.executable, "-E", "-B", "-s", "-S", name],
            cwd=work, stdout=subprocess.PIPE, text=True, encoding="utf-8",
            check=True, timeout=180,
        )
        output.extend(run.stdout.splitlines())
        print(f"OK   {name}")
    expected = (work / "Rerun.txt").read_text(encoding="utf-8").splitlines()
    if output != expected:
        diff = difflib.unified_diff(expected, output, "Rerun.txt", "observed", lineterm="")
        raise SystemExit("\n".join(diff))
    print("\n".join(output))
    print("OK   Arithmetic transcript reproduced. Run Verify.ps1 separately for Lean.")


if __name__ == "__main__":
    main()
