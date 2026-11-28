"""Elaborate the complete source tree, preserving hierarchy and positive-edge registers."""

import os
from pathlib import Path
import shutil
import subprocess
import sysconfig

ROOT = Path(__file__).resolve().parents[1]


def yosys():
    name = "yowasp-yosys.exe" if os.name == "nt" else "yowasp-yosys"
    local = Path(sysconfig.get_path("scripts")) / name
    tool = str(local) if local.is_file() else shutil.which(name)
    if not tool:
        raise SystemExit("Install the pinned requirements with this Python interpreter")
    return tool


def synthesize(root):
    build = root / "build"
    build.mkdir(exist_ok=True)
    sources = sorted(root.glob("vendor/photon/rtl/*.v")) + sorted(root.glob("rtl/*.v"))
    paths = " ".join(p.relative_to(root).as_posix() for p in sources)
    passes = (f"read_verilog {paths}; hierarchy -check -top duplex_replay; "
              "proc; opt_clean; check -assert; write_json build/netlist.json")
    subprocess.run([yosys(), "-Q", "-T", "-q", "-p", passes], cwd=root, check=True)
    return build / "netlist.json"


if __name__ == "__main__":
    synthesize(ROOT)
