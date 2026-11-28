"""Measure the generic gate cones that feed the two replay read ports of dr_store."""

from functools import cache
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sysconfig
import tempfile


ROOT = Path(__file__).resolve().parents[1]
BASELINE_SHA256 = "3e7c0c83a438cb16d18d396cf888c855623412cbc23711dff96be93d72a32b0e"
PASSES = ("read_verilog store.v; hierarchy -check -top dr_store; "
          "proc; flatten; opt; techmap; opt; write_json mapped.json")


def original_source(current):
    # Recover the exact pre-optimization module text even in a shallow checkout.
    start = current.index("    function [63:0] read_word;", current.index("module dr_span8 ("))
    stop = current.index("    endfunction", start) + len("    endfunction")
    choices = [f"address == 3'd{i} ? image[{64*i} +: 64] :" for i in range(7)]
    priority = """    function [63:0] read_word;
        input [511:0] image;
        input [2:0] address;
        begin
            read_word = """ + "\n                        ".join(choices + ["image[448 +: 64];"]) + """
        end
    endfunction"""
    source = current[:start] + priority + current[stop:]
    if hashlib.sha256(source.encode()).hexdigest() != BASELINE_SHA256:
        raise ValueError("reconstructed baseline does not match the recorded store.v")
    return source


def mapped_cost(executable, source):
    with tempfile.TemporaryDirectory(prefix="replay-store-gates-") as directory:
        work = Path(directory)
        (work / "store.v").write_text(source, encoding="utf-8")
        subprocess.run([executable, "-Q", "-T", "-q", "-p", PASSES], cwd=work, check=True)
        gates = json.loads((work / "mapped.json").read_text())["modules"]["dr_store"]

    inputs = {b for p in gates["ports"].values() if p["direction"] == "input" for b in p["bits"]}
    drivers = {}
    for cell in gates["cells"].values():
        if cell["type"] == "$scopeinfo" and not cell["connections"]:
            continue
        dirs = cell["port_directions"]
        fanin = [b for name, wires in cell["connections"].items() if dirs[name] == "input" for b in wires]
        outputs = [b for name, wires in cell["connections"].items() if dirs[name] == "output" for b in wires]
        if len(outputs) != 1 or not cell["type"].startswith("$_"):
            raise ValueError(f"expected a single-output primitive, found {cell['type']}")
        outputs_bit, = outputs
        drivers[outputs_bit] = fanin

    visited = set()

    @cache
    def depth(bit):
        if bit in inputs or bit in ("0", "1"):
            return 0
        visited.add(bit)
        return 1 + max(depth(wire) for wire in drivers[bit])

    worst = max(depth(bit) for port in ("v0", "v1") for bit in gates["ports"][port]["bits"])
    return len(visited), worst


def main():
    exe = "yowasp-yosys.exe" if os.name == "nt" else "yowasp-yosys"
    local = Path(sysconfig.get_path("scripts")) / exe
    yosys = str(local) if local.is_file() else shutil.which(exe)
    if not yosys:
        raise SystemExit("Install the pinned requirements with this Python first")
    current = (ROOT / "rtl/store.v").read_text(encoding="utf-8")
    circuits = (("priority", original_source(current), (33450, 16)), ("balanced", current, (33422, 9)))
    for label, source, expected in circuits:
        cells, levels = mapped_cost(yosys, source)
        print(f"{label:8s}  {cells:6d} read-cone gates   {levels:2d} longest gate path", flush=True)
        if (cells, levels) != expected:
            raise SystemExit(f"{label} read network differs from the recorded (gates, depth) {expected}")


if __name__ == "__main__":
    main()
