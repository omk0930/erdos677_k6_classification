"""Verify the Lean 4 proof modules for Erdős Problem 677 (k = 6).

Compiles the exact minimal dependency chain for `LengthSixReduction.lean`:
  1. formal/FormalConjecturesForMathlib/Algebra/GCDMonoid/Finset.lean
  2. LCMProof.lean
  3. LengthSixReduction.lean

Checks the pinned Lean 4.35.0-rc2 and Mathlib4 commits (unless `--allow-unpinned`
is passed), verifies zero `sorryAx` and zero forbidden dependency on
`Erdos677.erdos_677`, and writes the full transcript to `lean-full-verify.log`.

Toolchain resolution order:
  1. Environment variables `LEAN_BIN` and `MATHLIB_DIR` (or `LEAN_WORK_DIR`
     containing `lean-4.35.0-rc2-*/bin/lean[.exe]` and `mathlib4/`).
  2. Active `lake env` (`lean` on PATH with `LEAN_PATH` already populated).
  3. Ancestor directory search for `work/aca-lean-4.35.0-rc2`.
"""

import argparse
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent

EXPECTED_LEAN_COMMIT = "11acb17ec6b07a8f9e9173e6845197929540936b"
EXPECTED_MATHLIB_PIN = "065356127b1dc0016f66b7283ce0ce2c4055aa55"


def _find_lean_in_work(work_dir: Path):
    for pattern in ("lean-4.35.0-rc2-*/bin/lean.exe", "lean-4.35.0-rc2-*/bin/lean", "lean*/bin/lean.exe", "lean*/bin/lean"):
        matches = sorted(work_dir.glob(pattern))
        if matches:
            return matches[0]
    return None


def resolve_toolchain():
    # 1. Explicit LEAN_BIN + MATHLIB_DIR
    lean_env = os.environ.get("LEAN_BIN")
    mathlib_env = os.environ.get("MATHLIB_DIR")
    if lean_env and mathlib_env:
        return Path(lean_env), Path(mathlib_env), False

    # 2. Explicit LEAN_WORK_DIR
    work_env = os.environ.get("LEAN_WORK_DIR")
    if work_env:
        w = Path(work_env)
        lb = _find_lean_in_work(w)
        ml = w / "mathlib4"
        if lb and lb.exists() and ml.exists():
            return lb, ml, False
        raise SystemExit(f"LEAN_WORK_DIR={w} does not contain a valid Lean binary and mathlib4/ directory.")

    # 3. Active `lake env` (lean on PATH and LEAN_PATH already set)
    which_lean = shutil.which("lean")
    if which_lean and os.environ.get("LEAN_PATH"):
        ml = Path(mathlib_env) if mathlib_env else None
        return Path(which_lean), ml, True

    # 4. Ancestor search for work/aca-lean-4.35.0-rc2
    for parent in [HERE, *HERE.parents]:
        cand = parent / "work" / "aca-lean-4.35.0-rc2"
        if cand.exists():
            lb = _find_lean_in_work(cand)
            ml = cand / "mathlib4"
            if lb and ml.exists():
                return lb, ml, False

    raise SystemExit(
        "Could not locate Lean 4 and Mathlib4.\n"
        "Set LEAN_WORK_DIR (containing lean-4.35.0-rc2-*/bin/lean and mathlib4/), "
        "or set LEAN_BIN and MATHLIB_DIR, or run inside `lake env python -X utf8 verify_all_lean.py`."
    )


def check_pins(lean_bin: Path, mathlib_dir: Path | None, allow_unpinned: bool) -> tuple[str, str]:
    version = subprocess.check_output([str(lean_bin), "--version"], text=True).strip()
    if not allow_unpinned and EXPECTED_LEAN_COMMIT not in version:
        raise SystemExit(
            f"Unexpected Lean version: {version}\n"
            f"Expected commit {EXPECTED_LEAN_COMMIT} (pass --allow-unpinned to override)."
        )

    mathlib_pin = "external (lake env)"
    if mathlib_dir is not None:
        head_file = mathlib_dir / ".git" / "HEAD"
        if head_file.exists():
            head = head_file.read_text(encoding="utf-8").strip()
            if head.startswith("ref: "):
                ref_path = mathlib_dir / ".git" / head[5:].strip()
                if ref_path.exists():
                    head = ref_path.read_text(encoding="utf-8").strip()
            mathlib_pin = head
            if not allow_unpinned and head != EXPECTED_MATHLIB_PIN:
                raise SystemExit(
                    f"Expected Mathlib pin {EXPECTED_MATHLIB_PIN}, got {head} "
                    f"(pass --allow-unpinned to override)."
                )
        elif not allow_unpinned:
            raise SystemExit(f"Could not read Mathlib git HEAD at {head_file}")
    elif not allow_unpinned:
        raise SystemExit(
            "MATHLIB_DIR not set so Mathlib commit pin cannot be verified "
            "(set MATHLIB_DIR or pass --allow-unpinned)."
        )
    return version, mathlib_pin


def build_lean_path(output: Path, mathlib_dir: Path | None, use_env_lean_path: bool) -> str:
    if use_env_lean_path:
        return os.pathsep.join([str(output), os.environ["LEAN_PATH"]])
    assert mathlib_dir is not None
    pkg_root = mathlib_dir / ".lake" / "packages"
    dirs = [
        output,
        mathlib_dir / ".lake" / "build" / "lib" / "lean",
        pkg_root / "aesop" / ".lake" / "build" / "lib" / "lean",
        pkg_root / "batteries" / ".lake" / "build" / "lib" / "lean",
        pkg_root / "importGraph" / ".lake" / "build" / "lib" / "lean",
        pkg_root / "LeanSearchClient" / ".lake" / "build" / "lib" / "lean",
        pkg_root / "plausible" / ".lake" / "build" / "lib" / "lean",
        pkg_root / "proofwidgets" / ".lake" / "build" / "lib" / "lean",
        pkg_root / "Qq" / ".lake" / "build" / "lib" / "lean",
    ]
    return os.pathsep.join(str(d) for d in dirs if d.exists() or d == output)


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify Lean 4 proofs for Erdős Problem 677 (k = 6).")
    parser.add_argument("--allow-unpinned", action="store_true", help="Skip strict Lean/Mathlib commit pin checks.")
    args = parser.parse_args()

    lean_bin, mathlib_dir, use_env_lean_path = resolve_toolchain()
    version, mathlib_pin = check_pins(lean_bin, mathlib_dir, args.allow_unpinned)

    lines = [version, f"Mathlib pin: {mathlib_pin}"]
    print(lines[0], flush=True)
    print(lines[1], flush=True)

    with tempfile.TemporaryDirectory(prefix="verify-erdos677-k6-") as tmp:
        output = Path(tmp)
        env = {**os.environ, "LEAN_PATH": build_lean_path(output, mathlib_dir, use_env_lean_path)}
        official = Path("FormalConjecturesForMathlib/Algebra/GCDMonoid/Finset.lean")
        jobs = [
            (HERE / "formal", official, output / official.with_suffix(".olean")),
            (HERE, Path("LCMProof.lean"), output / "LCMProof.olean"),
            (HERE, Path("LengthSixReduction.lean"), output / "LengthSixReduction.olean"),
        ]
        for root, relative, target in jobs:
            cmd = [str(lean_bin), "-j", "1", f"--root={root}"]
            if target:
                target.parent.mkdir(parents=True, exist_ok=True)
                cmd.extend(["-o", str(target)])
            cmd.append(str(root / relative))
            result = subprocess.run(
                cmd, env=env, check=False, capture_output=True, text=True,
                encoding="utf-8", errors="replace", timeout=240,
            )
            combined = (result.stdout + result.stderr).strip()
            if result.returncode != 0:
                print(f"FAILED {relative} (exit {result.returncode}):\n{combined}", flush=True)
                raise SystemExit(result.returncode)
            if "sorryAx" in combined or "uses `sorry`" in combined:
                raise ValueError(f"Unproved dependency (`sorryAx`) in {relative}")
            if "Erdos677.erdos_677" in combined:
                raise ValueError(f"Forbidden dependency in {relative}")
            header = f"=== {relative} ==="
            print(header, flush=True)
            if combined:
                print(combined, flush=True)
            lines.append(header)
            if combined:
                lines.append(combined)

    log_path = HERE / "lean-full-verify.log"
    log_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"ALL MODULES VERIFIED CLEANLY. Log saved to {log_path}", flush=True)


if __name__ == "__main__":
    main()
