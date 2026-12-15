"""Re-elaborate from source, audit the printed dependencies and run a negative control."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
allowed = {"Classical.choice", "propext", "Quot.sound"}


def run(args, *, expect_success=True, env=None):
    p = subprocess.run(args, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, env=env)
    if expect_success and p.returncode:
        raise SystemExit(p.stdout + f"\n{args[0]} returned {p.returncode}")
    return p


def check_module(name, tmp, env, targets, replay):
    src = Path(name + ".lean")
    data = src.read_bytes()
    print(f"{src.name} SHA-256 {hashlib.sha256(data).hexdigest()}", flush=True)
    # This source check supplements elaboration and the dependency audit.
    if re.search(rb"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b", data):
        raise SystemExit(f"Unexpected declaration or proof shortcut in {src}")
    result = run(["lean", "-o", str(tmp / (name + ".olean")), str(src)], env=env)
    print(result.stdout.strip(), flush=True)
    if "warning:" in result.stdout or "error:" in result.stdout:
        raise SystemExit("Warnings or errors during elaboration")
    found = {}
    for theorem, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout):
        deps = {s.strip() for s in axioms.split(",") if s.strip()}
        if not deps <= allowed:
            raise SystemExit(f"Unexpected dependencies for {theorem}: {deps - allowed}")
        found[theorem] = deps
    if not set(targets) <= found.keys():
        raise SystemExit(f"Missing dependency report for {set(targets) - found.keys()}")
    if replay:
        fresh = ["--fresh"] if name == "SingleZero" else []
        result = run(["leanchecker", *fresh, "--verbose", name], env=env)
        print(result.stdout.strip(), flush=True)
        if name not in result.stdout:
            raise SystemExit("Could not verify the replay target")
        print(("Fresh kernel replay" if fresh else "Kernel replay") + f" passed for {name}.", flush=True)


def main():
    version = run(["lean", "--version"]).stdout.strip()
    print(version)
    replay = "version 4.33.1," in version
    if replay and not shutil.which("leanchecker"):
        raise SystemExit("Use the complete pinned toolchain including leanchecker.")
    if not replay:
        print("Additional version check only. Fresh replay is run with Lean 4.33.1.")
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        env = dict(os.environ, LEAN_PATH=str(tmp))
        check_module("SingleZero", tmp, env, [
            "Knight.shannon_greedy", "Knight.unique", "Knight.exceptions",
            "Knight.from_rule", "Knight.single_zero", "Knight.shannon_single_zero"
        ], replay)
        check_module("Parity", tmp, env, ["Knight.Parity.reduction"], replay)
        check_module("Matching", tmp, env, ["Matching.fiveEdgeBound"], replay)
        check_module("NearTop", tmp, env, ["NearTop.productUnique", "NearTop.padded"], replay)
        check_module("Collision", tmp, env, ["Collision.loss_lower_bound"], replay)
        bad = tmp / "RejectFalse.lean"
        bad.write_text("import Init\ntheorem reject_false : (0 : Nat) = 1 := by rfl\n")
        rejection = run(["lean", str(bad)], expect_success=False, env=env)
        if rejection.returncode == 0 or "error" not in rejection.stdout or "rfl" not in rejection.stdout:
            raise SystemExit("Negative control failed: " + rejection.stdout)
        print("Negative control passed. Lean rejected the proposed proof of 0 = 1.")


if __name__ == "__main__":
    main()
