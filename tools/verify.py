"""Elaborate the whole chip, check freshness, rebuild Lean and audit transitive axioms."""

import argparse
import subprocess
import sys

from extract import extract
from synth import ROOT, synthesize


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    parser.add_argument("--mutation", action="store_true")
    args = parser.parse_args()
    synthesize(ROOT)
    extract(ROOT, update=args.regenerate)
    for target in ("Photon", "Duplex.ControlRTL", "Duplex.StoreProof", "Duplex"):
        subprocess.run(["lake", "build", target], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "tools/audit.lean"], cwd=ROOT, check=True)
    if args.mutation:
        subprocess.run([sys.executable, "tools/mutations.py"], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
