"""Translate this design's elaborated Yosys hierarchy to two-state Lean functions."""

import argparse
import json
from pathlib import Path


def ports(spec):
    return {key: int(width) for key, width in (item.split(":") for item in spec.split())}


MODULES = {
    "ph_history": (ports("history:32 v0:1 v1:1 m0:4 m1:4"), ports("past1:32 updated:32")),
    "ph_bin": (ports("a:17 b:17 c:17 wr:2 next_wr:2 take:1 seal:1 hit0:1 hit1:1"), ports("na:17 nb:17 nc:17")),
    "ph_crc": (ports("crc:16 data:32"), ports("updated_crc:16")),
    "ph_ring": (ports("rst:1 valid:1 cut:1 ready:1 wr:2 rd:2 count:2 pos:8"),
                ports("in_ready:1 out_valid:1 take:1 seal:1 pop:1 nwr:2 nrd:2 ncount:2 npos:8")),
    "ph_format": (ports("pos:8 meta:28 bin:17 crc:16"), ports("word:32")),
    "ph_tile": (ports("a:272 b:272 c:272 wr:2 next_wr:2 take:1 seal:1 v0:1 v1:1 "
                      "m0:4 m1:4 p0:4 p1:4 pairs:16 lag_en:1"), ports("na:272 nb:272 nc:272")),
}
TOP = "photon_frames"
CHILDREN = {"ph_tile": ["ph_bin"], TOP: ["ph_history", "ph_ring", "ph_tile", "ph_format", "ph_crc"]}
TOP_PORTS = (ports("clk:1 rst:1 in_valid:1 cut:1 v0:1 v1:1 m0:4 m1:4 next_pairs:16 next_lags:8 out_ready:1"),
             ports("in_ready:1 out_valid:1 out_word:32"))
REGS = ports("a_q:2176 b_q:2176 c_q:2176 wr_q:2 rd_q:2 count_q:2 pos_q:8 crc_q:16 epoch_q:12 "
             "ticks_q:16 pairs_q:16 lags_q:8 hist_q:32 meta0_q:28 meta1_q:28 meta2_q:28")
BITWISE = {"$and": "&&&", "$or": "|||", "$xor": "^^^", "$add": "+", "$sub": "-"}
LOGICAL = {"$logic_and": "&&", "$logic_or": "||"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def number(params, key):
    digits = params[key]
    require(isinstance(digits, str) and digits and set(digits) <= {"0", "1"},
            f"invalid binary parameter {key}: {digits}")
    return int(digits, 2)


def validate_cell(cell, inputs, outputs, parameters):
    directions = {**dict.fromkeys(inputs, "input"), **dict.fromkeys(outputs, "output")}
    require(directions == cell["port_directions"], f"unexpected ports on {cell['type']}")
    require(set(cell["connections"]) == set(directions), "unexpected connection")
    require(set(cell["parameters"]) == set(parameters), f"unexpected parameters on {cell['type']}")



def bv(width):
    return f"BitVec {width}"


def result_type(outputs):
    return " × ".join(map(bv, outputs.values()))


def product(words):
    return words[0] if len(words) == 1 else "(" + ", ".join(words) + ")"


def projection(index, count):
    return ".2" * index + (".1" if index < count - 1 else "")


class Extractor:
    def __init__(self, name, module):
        self.top = name == TOP
        self.module = module
        self.name = name
        self.ports = module["ports"]
        self.inputs, self.outputs = TOP_PORTS if self.top else MODULES[name]
        self.sources, self.widths = {}, {}
        self.next_bits, self.state_bits = {}, {}
        self.comb, self.names = {}, {}
        self.active = set()
        self.lines = []
        require(not module.get("memories") and not module.get("processes"), "unlowered state or processes")
        require(not any("init" in n.get("attributes", {}) for n in module["netnames"].values()),
                "initial register values are unsupported")
        require(self.ports.keys() == (self.inputs | self.outputs).keys(), f"unexpected port set in {name}")
        for port, width in (self.inputs | self.outputs).items():
            desc = self.ports[port]
            require(desc["direction"] == ("input" if port in self.inputs else "output"), "incorrect direction")
            self.check_shape(desc, width)
            if port in self.inputs:
                self.drive(("input", port), desc["bits"])
        if self.top:
            for reg, width in REGS.items():
                desc = module["netnames"][reg]
                self.check_shape(desc, width)
                self.drive(("state", reg), desc["bits"])
                self.state_bits[reg] = desc["bits"]
        for instance, cell in module["cells"].items():
            op = cell["type"]
            if op == "$dff":
                require(self.top, "unexpected register in leaf")
                self.register(cell)
                continue
            self.comb[instance] = cell
            if op in MODULES:
                require(op in CHILDREN.get(self.name, []), f"unexpected nested instance of {op}")
                inputs, outputs = MODULES[op]
                validate_cell(cell, inputs, outputs, [])
                for pin, width in (inputs | outputs).items():
                    require(len(cell["connections"][pin]) == width, "instance width mismatch")
            else:
                outputs = {"Y": None}
                require("Y" in cell["connections"], f"unsupported cell {op}")
            for pin in outputs:
                self.drive((instance, pin), cell["connections"][pin])
        require(set(self.next_bits) == {bit for bits in self.state_bits.values() for bit in bits},
                "register outputs differ from the modeled state bits")

    @staticmethod
    def check_shape(desc, width):
        require(len(desc["bits"]) == width and not any(desc.get(attr, 0)
                for attr in ("upto", "offset", "signed")), "unsupported vector shape")

    def drive(self, key, bits):
        require(bits, "zero width")
        self.widths[key] = len(bits)
        for offset, bit in enumerate(bits):
            require(type(bit) is int and bit not in self.sources, f"constant or multiply driven bit {bit}")
            self.sources[bit] = (key, offset)

    def register(self, cell):
        validate_cell(cell, ["D", "CLK"], ["Q"], ["WIDTH", "CLK_POLARITY"])
        p, c = cell["parameters"], cell["connections"]
        require(number(p, "CLK_POLARITY") == 1 and c["CLK"] == self.ports["clk"]["bits"],
                "register outside the rising-edge clock domain")
        require(number(p, "WIDTH") == len(c["Q"]) == len(c["D"]), "register width mismatch")
        for q, d in zip(c["Q"], c["D"]):
            require(type(q) is int and q not in self.next_bits, "duplicate or constant Q bit")
            self.next_bits[q] = d

    def word(self, key):
        kind, pin = key
        if kind == "input":
            require(pin != "clk", "clock used as data")
            return "i." + pin if self.top else f"«{pin}»"
        if kind == "state":
            return "s." + pin
        name = self.emit(kind)
        op = self.comb[kind]["type"]
        if op in MODULES:
            pins = list(MODULES[op][1])
            return name + projection(pins.index(pin), len(pins))
        return name

    def signal(self, bits):
        """Yosys lists least-significant bit first, including concatenation operands."""
        pieces = []
        index = 0
        while index < len(bits):
            bit = bits[index]
            end = index + 1
            if type(bit) is str:
                while end < len(bits) and type(bits[end]) is str:
                    end += 1
                digits = "".join(reversed(bits[index:end]))
                require(set(digits) <= {"0", "1"}, f"non-binary constant {digits!r} in RTL")
                pieces.append(f"({int(digits, 2)} : BitVec {end - index})")
            else:
                require(type(bit) is int and bit in self.sources, f"undriven wire bit {bit}")
                key, low = self.sources[bit]
                while end < len(bits) and self.sources.get(bits[end]) == (key, low + end - index):
                    end += 1
                expr = self.word(key)
                width = end - index
                if low or width != self.widths[key]:
                    expr = f"(BitVec.extractLsb' {low} {width} {expr})"
                pieces.append(expr)
            index = end
        require(pieces, "empty signal")
        return pieces[0] if len(pieces) == 1 else "(" + " ++ ".join(reversed(pieces)) + ")"

    def emit(self, name):
        if name in self.names:
            return self.names[name]
        require(name not in self.active, f"combinational cycle at {name}")
        self.active.add(name)
        cell = self.comb[name]
        op = cell["type"]
        if op in MODULES:
            inputs, outputs = MODULES[op]
            expr = op + " " + " ".join(self.signal(cell["connections"][p]) for p in inputs)
            typ = result_type(outputs)
        else:
            expr = self.expression(cell)
            typ = bv(len(cell["connections"]["Y"]))
        word = f"w{len(self.lines)}"
        self.lines.append(f"  let {word} : {typ} := {expr}")
        self.names[name] = word
        self.active.remove(name)
        return word

    def expression(self, cell):
        op, p, c = cell["type"], cell["parameters"], cell["connections"]
        if op == "$mux":
            validate_cell(cell, ["A", "B", "S"], ["Y"], ["WIDTH"])
            require(number(p, "WIDTH") == len(c["Y"]) == len(c["A"]) == len(c["B"])
                    and len(c["S"]) == 1, "mux width mismatch")
            sel, yes, no = (self.signal(c[k]) for k in ("S", "B", "A"))
            return f"if {sel} = 1 then {yes} else {no}"

        unary = op in {"$not", "$logic_not", "$reduce_or", "$reduce_bool"}
        binary = op in BITWISE or op in LOGICAL or op in {"$eq", "$ne", "$gt", "$lt", "$ge", "$le"}
        require(unary or binary, f"unsupported cell {op}")
        operands = ["A"] if unary else ["A", "B"]
        params = ["Y_WIDTH"] + [v + suffix for v in operands for suffix in ("_WIDTH", "_SIGNED")]
        validate_cell(cell, operands, ["Y"], params)
        for v in [*operands, "Y"]:
            require(number(p, v + "_WIDTH") == len(c[v]), f"width mismatch on {op}.{v}")
        require(all(number(p, v + "_SIGNED") == 0 for v in operands), f"signed {op}")
        a = self.signal(c["A"])
        if op == "$not" or op in BITWISE:
            require(all(len(c[v]) == len(c["Y"]) for v in operands), f"mixed widths on {op}")
            return f"~~~{a}" if unary else f"{a} {BITWISE[op]} {self.signal(c['B'])}"
        require(len(c["Y"]) == 1, f"expected predicate result on {op}")
        if unary:
            cmp = "==" if op == "$logic_not" else "!="
            return f"BitVec.ofBool ({a} {cmp} (0 : BitVec {len(c['A'])}))"
        b = self.signal(c["B"])
        if op in LOGICAL:
            return f"BitVec.ofBool (({a} != 0) {LOGICAL[op]} ({b} != 0))"
        require(len(c["A"]) == len(c["B"]), f"mixed widths on {op}")
        pred = {"$eq": "==", "$ne": "!=", "$gt": ">", "$lt": "<", "$ge": "≥", "$le": "≤"}[op]
        return f"BitVec.ofBool (decide ({a} {pred} {b}))" if op not in {"$eq", "$ne"} else f"BitVec.ofBool ({a} {pred} {b})"

    def generate(self):
        callbacks = []
        children = CHILDREN.get(self.name, [])
        for child in children:
            inputs, outputs = MODULES[child]
            typ = " → ".join([*(bv(w) for w in inputs.values()), result_type(outputs)])
            callbacks.append(f"    ({child} : {typ})")
        binding = "link_" + self.name if children else self.name
        if self.top:
            signature = [f"def {binding}", *callbacks, "    (s : State) (i : Inputs) : State × Pins :="]
            state = []
            for name, bits in self.state_bits.items():
                value = self.signal([self.next_bits[q] for q in bits])
                state.append(f"{name} := {value}")
            out = [f"{name} := {self.signal(self.ports[name]['bits'])}" for name in self.outputs]
            body = "({" + ", ".join(state) + "}, {" + ", ".join(out) + "})"
        else:
            args = " ".join(f"(«{p}» : {bv(w)})" for p, w in self.inputs.items())
            signature = [f"def {binding}", *callbacks, f"    {args} : {result_type(self.outputs)} :="]
            body = product([self.signal(self.ports[p]["bits"]) for p in self.outputs])
        require(self.names.keys() == self.comb.keys(), f"disconnected logic in {self.name}")
        definition = "\n".join([*signature, *self.lines, "  " + body])
        if children:
            definition += f"\n\ndef {self.name} := {binding} " + " ".join(children)
        return definition


def render(netlist):
    modules = netlist["modules"]
    require(set(modules) == {*MODULES, TOP}, "design hierarchy differs from declared modules")
    sections = [Extractor(name, modules[name]).generate() for name in [*MODULES, TOP]]
    return "\n\n".join([
        "-- Generated from Yosys JSON by tools/import_rtl.py.\nimport Photon.Types",
        "namespace Photon.Net", "set_option maxRecDepth 32768", *sections,
        "end Photon.Net\n"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("netlist", type=Path)
    parser.add_argument("--output", type=Path, default=Path("Photon/Extracted.lean"))
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = render(json.loads(args.netlist.read_text(encoding="utf-8")))
    if args.check:
        require(args.output.read_text(encoding="utf-8") == result, "tracked netlist model is stale")
    else:
        args.output.write_text(result, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError, OSError) as error:
        raise SystemExit(f"RTL extraction failed: {error}") from error
