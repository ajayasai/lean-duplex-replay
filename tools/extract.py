"""Extract replay logic and sequential composition; reproduce the inherited photon machine."""

import argparse
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "vendor/photon/tools/import_rtl.py"


def importer(name):
    spec = importlib.util.spec_from_file_location(name, LIB)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


photon = importer("photon_import")
g = importer("duplex_gates")
ports = g.ports
top = "duplex_replay"
core = "photon_frames"
core_instances = {"acq_a": "a", "acq_b": "b"}
registers = ports("wr:1 r0:1 r1:1 fill:8 p0:8 p1:8 q0:2 q1:2 slot0:8320 slot1:8320")
control = (ports("rst:1 sv:1 t0:1 t1:1 retry0:1 retry1:1 wr:1 r0:1 r1:1 fill:8 p0:8 p1:8 q0:2 q1:2"),
           ports("src_ready:1 v0:1 v1:1 take:1 publish:1 retire0:1 retire1:1 nwr:1 nr0:1 nr1:1 "
                 "nfill:8 np0:8 np1:8 nq0:2 nq1:2"))
modules = {"dr_control": control}
children = {}
for n in (2, 8, 16, 32, 64, 128):
    k = n.bit_length() - 1
    name = f"dr_span{n}"
    modules[name] = (ports(f"old:{64*n} data:64 rst:1 we:1 idx:{k} i0:{k} i1:{k}"),
                     ports(f"nxt:{64*n} v0:64 v1:64"))
    if n > 8:
        children[name] = [f"dr_span{n//2}"]
modules["dr_bank"] = (ports("old:8320 data:64 rst:1 we:1 idx:8 i0:8 i1:8"), ports("nxt:8320 v0:64 v1:64"))
modules["dr_store"] = (ports("a:8320 b:8320 data:64 rst:1 we:1 wr:1 idx:8 r0:1 i0:8 r1:1 i1:8"),
                       ports("na:8320 nb:8320 v0:64 v1:64"))
children.update(dr_bank=["dr_span128", "dr_span2"], dr_store=["dr_bank"])
g.MODULES = {**modules, core: photon.TOP_PORTS}
g.CHILDREN = {**children, top: [core, "dr_control", "dr_store"]}
g.REGS, g.TOP = registers, top
plane = "v0:1 v1:1 m0:4 m1:4 pairs:16 lags:8"
data_pins = " ".join(f"{p}_{field}" for p in ("a", "b") for field in plane.split())
g.TOP_PORTS = (ports("clk:1 rst:1 in_valid:1 cut:1 " + data_pins + " t0:1 t1:1 retry0:1 retry1:1"),
               ports("in_ready:1 v0:1 v1:1 w0:64 w1:64"))


class Composition(g.Extractor):
    """The two named stateful children each own a distinct copy of the recovered photon state."""

    def word(self, key):
        inst, port = key
        if inst in core_instances:
            return self.emit(inst) + ".2." + port
        return super().word(key)

    def emit(self, inst):
        if inst not in core_instances:
            return super().emit(inst)
        if inst in self.names:
            return self.names[inst]
        g.require(inst not in self.active, "combinational cycle through photon instance")
        self.active.add(inst)
        cell = self.comb[inst]
        c = cell["connections"]
        g.require(cell["type"] == core and c["clk"] == self.ports["clk"]["bits"], "wrong acquisition clock or type")
        fields = [f"{key} := {self.signal(c[key])}" for key in photon.TOP_PORTS[0] if key != "clk"]
        name = f"w{len(self.lines)}"
        value = "{" + ", ".join(fields) + "}"
        self.lines.append(f"  let {name} := acquire s.{core_instances[inst]} {value}")
        self.names[inst] = name
        self.active.remove(inst)
        return name

    def generate(self):
        actual = {i for i, c in self.comb.items() if c["type"] == core}
        g.require(actual == core_instances.keys(), "expected exactly two named stateful cores")
        args = ["    (acquire : Photon.State → Photon.Inputs → Photon.State × Photon.Pins)"]
        for child in ("dr_control", "dr_store"):
            ins, outs = modules[child]
            sig = " → ".join([*map(g.bv, ins.values()), g.result_type(outs)])
            args.append(f"    ({child} : {sig})")
        fields = [f"{field} := {self.emit(inst)}.1" for inst, field in core_instances.items()]
        for key, bits in self.state_bits.items():
            fields.append(f"{key} := {self.signal([self.next_bits[b] for b in bits])}")
        pins = [f"{key} := {self.signal(self.ports[key]['bits'])}" for key in self.outputs]
        g.require(self.names.keys() == self.comb.keys(), "unaccounted logic in top")
        pair = "  ({" + ", ".join(fields) + "}, {" + ", ".join(pins) + "})"
        return "\n".join(["def link_duplex_replay", *args, "    (s : State) (i : Inputs) : State × Pins :=",
                          *self.lines, pair, "", "def duplex_replay := link_duplex_replay Photon.Net.photon_frames dr_control dr_store"])


def render(netlist):
    all_modules = netlist["modules"]
    inherited = {*photon.MODULES, core}
    g.require(set(all_modules) == inherited | set(modules) | {top}, "unexpected elaborated hierarchy")
    inherited_model = photon.render({"modules": {k: all_modules[k] for k in inherited}})
    new_model = "\n\n".join([
        "-- Generated from the complete elaborated RTL.\nimport Duplex.Types\nimport Photon.Extracted",
        "namespace Duplex.Net", "set_option maxRecDepth 65536",
        *(g.Extractor(k, all_modules[k]).generate() for k in modules),
        Composition(top, all_modules[top]).generate(), "end Duplex.Net\n"])
    return inherited_model, new_model


def extract(root, update=False):
    netlist = json.loads((root / "build/netlist.json").read_text(encoding="utf-8"))
    inherited, new = render(netlist)
    baseline = (root / "vendor/photon/Photon/Extracted.lean").read_text(encoding="utf-8")
    g.require(baseline == inherited, "actual acquisition netlist differs from the proven photon module")
    destination = root / "Duplex/Extracted.lean"
    if update:
        destination.write_text(new, encoding="utf-8", newline="\n")
    else:
        g.require(destination.read_text(encoding="utf-8") == new, "replay Lean netlist is stale")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    extract(ROOT, parser.parse_args().regenerate)
