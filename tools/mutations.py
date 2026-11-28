"""Require concrete kernel-checked counterexamples and failure of the original RTL theorem."""

from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from extract import extract
from synth import ROOT, synthesize


@dataclass(frozen=True)
class Fault:
    name: str
    file: str
    old: str
    new: str
    spec: str
    proof: str
    theorem: str
    witness: str


FAULTS = (
    Fault("Lose the slow subscriber's ownership", "dr_control.v",
          "r1 ? q1[1] : q1[0]", "r1 ? q0[1] : q0[0]",
          "Control", "ControlRTL", "control_refines", """
def good := Ctrl.step ⟨1,1,0,0,0,0,0,1⟩ ⟨0,0,0,1,0,0⟩
def bad := Net.dr_control 0 0 0 1 0 0 1 1 0 0 0 0 0 1
example : good.v1 = 1 ∧ bad.2.2.1 = 0 := by decide
example : good.v1 ≠ bad.2.2.1 := by decide
"""),
    Fault("Ignore a retry on a partially consumed frame", "dr_control.v",
          "np0 = flush || retry0 || retire0", "np0 = flush || retire0",
          "Control", "ControlRTL", "control_refines", """
def good := Ctrl.step ⟨1,0,0,0,37,0,1,1⟩ ⟨0,0,1,0,1,0⟩
def bad := Net.dr_control 0 0 1 0 1 0 1 0 0 0 37 0 1 1
def badPos := bad.2.2.2.2.2.2.2.2.2.2.2.1
example : good.next.p0 = 0 ∧ badPos = 37 := by decide
example : good.next.p0 ≠ badPos := by decide
"""),
    Fault("Read the adjacent word in the two-word tail", "store.v",
          "read_word = address == 1'd0 ? image[0 +: 64]", "read_word = address == 1'd1 ? image[0 +: 64]",
          "StoreRouting", "StoreProof", "span2_refines", """
def image : BitVec 128 := 29#64 ++ 11#64
def good := (Store.region 2 1 image 0 0 0 0 0 1).2.1
def bad := (Net.dr_span2 image 0 0 0 0 0 1).2.1
example : good = 11 ∧ bad = 29 := by decide
example : good ≠ bad := by decide
"""),
    Fault("Sample plane A in place of plane B", "duplex_replay.v",
          ".m0(b_m0), .m1(b_m1)", ".m0(b_m0), .m1(a_m1)",
          "Spec", "Wiring", "binding_refines", """
def beat : Inputs := ⟨0,1,0, 0,0,0,0,65535,255, 0,1,0,2,65535,255, 0,0,0,0⟩
def good := (step initial beat).1.b.hist_q
def bad := (Net.duplex_replay initial beat).1.b.hist_q
example : good = 2 ∧ bad = 0 := by decide
example : good ≠ bad := by decide
"""),
)


def run(cmd, directory, env=None, check=True):
    res = subprocess.run(cmd, cwd=directory, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if check and res.returncode:
        raise RuntimeError(f"{cmd} failed\n{res.stdout[:18000]}")
    return res


def assert_rejected(res, file, theorem):
    lines = file.read_text(encoding="utf-8").splitlines()
    begin = next(i for i, line in enumerate(lines, 1) if re.match(rf"theorem {theorem}\b", line))
    end = next((i for i, line in enumerate(lines[begin:], begin + 1)
                if re.match(r"^(?:private )?(?:theorem|def|end)\b", line)), len(lines) + 1)
    errs = re.findall(r"(\w+\.lean):(\d+):\d+: error(?:\([^)]*\))?: ([^\n]*)", res.stdout)
    reasons = ("counterexample", "unsolved goals", "not definitionally equal", "tactic `rfl` failed")
    if res.returncode == 0 or not errs or any(f != file.name or not begin <= int(n) < end
            or not any(r in msg.lower() for r in reasons) for f, n, msg in errs):
        raise RuntimeError(f"unexpected diagnostic for {theorem}\n{res.stdout[:18000]}")


def copy_compiled(src, dst):
    try:
        os.link(src, dst)
    except OSError:
        shutil.copy2(src, dst)
    return dst


def exercise(fault, project, lean, external):
    for directory in ("rtl", "Duplex", "vendor/photon/rtl"):
        shutil.copytree(ROOT / directory, project / directory)
    inherited = Path("vendor/photon/Photon/Extracted.lean")
    (project / inherited.parent).mkdir()
    shutil.copy2(ROOT / inherited, project / inherited)
    file = project / "rtl" / fault.file
    source = file.read_text(encoding="utf-8")
    if source.count(fault.old) != 1:
        raise ValueError(f"{fault.name}: expected exactly one matching mutation site")
    file.write_text(source.replace(fault.old, fault.new), encoding="utf-8")
    synthesize(project)
    extract(project, update=True)
    # Only the binary-identical, re-extracted acquisition subtree can reuse its proof objects.
    # No compiled Duplex declaration from the original build is visible to the mutant.
    lib = ROOT / ".lake/build/lib/lean"
    shutil.copytree(lib / "Photon", project / "Photon", copy_function=copy_compiled)
    for old in lib.glob("Photon.olean*"):
        copy_compiled(old, project / old.name)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(project), *external]))
    built = set()

    def deps(path):
        return re.findall(r"^import Duplex\.(\w+)$", path.read_text(encoding="utf-8"), re.M)

    def build(module):
        if module in built:
            return
        path = project / "Duplex" / (module + ".lean")
        for d in deps(path):
            build(d)
        run([lean, "-o", path.with_suffix(".olean"), path], project, env)
        built.add(module)

    proof = project / "Duplex" / (fault.proof + ".lean")
    for mod in ["Extracted", fault.spec, *deps(proof)]:
        build(mod)
    file = project / "Witness.lean"
    file.write_text(f"import Duplex.Extracted\nimport Duplex.{fault.spec}\nopen Duplex\n"
                    "set_option maxRecDepth 32768\n" + fault.witness, encoding="utf-8")
    run([lean, file], project, env)
    assert_rejected(run([lean, proof], project, env, check=False), proof, fault.theorem)
    print(f"{fault.name}: counterexample checked and {fault.theorem} rejected", flush=True)


def main():
    query = 'import json,os,shutil; print(json.dumps([shutil.which("lean"),os.environ["LEAN_PATH"]]))'
    lean, search = json.loads(run(["lake", "env", sys.executable, "-c", query], ROOT).stdout.splitlines()[-1])
    lib = (ROOT / ".lake/build/lib/lean").resolve()
    external = [str(Path(p).resolve()) for p in search.split(os.pathsep) if p and Path(p).resolve() != lib]
    for fault in FAULTS:
        with tempfile.TemporaryDirectory(prefix="duplex-replay-mutant-") as work:
            exercise(fault, Path(work), lean, external)


if __name__ == "__main__":
    main()
