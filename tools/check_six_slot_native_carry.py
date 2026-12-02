#!/usr/bin/env python3
"""Build the native DIMACS carry proof in an isolated Lean 4.19.0 Lake package."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCES = (
    "LangtonsAntArithRefinement", "NativeBandWidthSimulation",
    "SixSlotZeroMarkerCarry", "SixSlotNativeCarryBridge",
    "SixSlotNativeCarryWitness", "SixSlotNativeDIMACS", "SixSlotNativeCarryRAM",
)
FINAL = "SixSlotNativeCarry.NativeRAM.noPolynomialNativeDIMACS"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake", help="Lean 4.19.0 Lake executable")
    args = parser.parse_args()
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env["PATH"] = str(lake.parent) + os.pathsep + env.get("PATH", "")
    with tempfile.TemporaryDirectory(prefix="six-slot-native-carry-") as tmp:
        build = Path(tmp)
        (build / "lean-toolchain").write_text("leanprover/lean4:v4.19.0\n")
        for module in SOURCES:
            source = ROOT / "lean" / (module + ".lean")
            if module.startswith("SixSlot") and re.search(r"\b(?:sorry|admit|native_decide|ofReduceBool|extern)\b|^\s*axiom\s",
                         source.read_text(), re.MULTILINE):
                raise SystemExit(f"Forbidden proof construct in {source}")
            shutil.copyfile(source, build / source.name)
        (build / "lakefile.toml").write_text(
            'name = "SixSlotNativeCarry"\ndefaultTargets = ["Carry"]\n'
            '[[lean_lib]]\nname = "Carry"\nroots = ' + json.dumps(SOURCES)
            + '\nleanOptions = { warningAsError = true }\n'
        )
        version = subprocess.check_output([lake, "env", "lean", "--version"],
                                          cwd=build, env=env, text=True)
        if "(version 4.19.0," not in version:
            raise SystemExit(f"Expected Lean 4.19.0, found {version.strip()}")
        print(version, end="")
        result = subprocess.run([lake, "build"], cwd=build, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="")
        if result.returncode:
            raise SystemExit(result.returncode)
        for deps in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result.stdout):
            if not set(map(str.strip, deps.split(","))) <= ALLOWED:
                raise SystemExit(f"Unexpected axiom dependency: {deps}")
        final = re.search(rf"'{re.escape(FINAL)}' depends on axioms:\s*\[([^\]]*)\]",
                          result.stdout)
        if final is None or set(map(str.strip, final[1].split(","))) != ALLOWED:
            raise SystemExit("Final theorem axiom report missing or unexpected")
        print("Verified final theorem and checked all reported axiom dependencies.")


if __name__ == "__main__":
    main()
