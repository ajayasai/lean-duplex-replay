import BVS.Tactic
import Lean.Meta.Tactic.BVDecide.External

namespace Photon.Checked
open Lean Elab Tactic

/-- Use the cross-platform solver, interrupt and timeout handling shipped with Lean. -/
def solve (formula : Array (List (Nat × Bool))) (_base : String) (timeout : Nat) :
    CoreM ByteArray := do
  IO.FS.withTempFile fun cnfHandle cnfPath => do
    cnfHandle.putStr (BVS.Driver4.dimacs formula)
    cnfHandle.flush
    IO.FS.withTempFile fun _ proofPath => do
      let solver := ((← IO.appDir) / "cadical").withExtension System.FilePath.exeExtension
      let .unsat ← Meta.Tactic.BVDecide.External.satQuery solver cnfPath proofPath timeout true .proof
        | throwError "bv_checked found a counterexample"
      IO.FS.readBinFile proofPath

/-- Specialize an upstream driver using a different implementation of one callback.
    Only tactic code is specialized. The checker theorems are used directly by BVS. -/
private def withCallback (source target fromName toName : Name) : CoreM Unit := do
  let .defnInfo driver ← getConstInfo source | throwError "expected a BVS driver definition"
  unless driver.value.getUsedConstants.contains fromName do
    throwError "upstream driver {source} no longer calls {fromName}"
  let value := driver.value.replace fun e => match e with
    | .const name levels => if name == fromName then some (mkConst toName levels) else none
    | _ => none
  modifyEnv (markMeta · target)
  addAndCompile <| .defnDecl { driver with name := target, value }

run_cmd Lean.Elab.Command.liftCoreM do
  withCallback ``BVS.KTactic.proveUnsatOf `Photon.Checked.proveUnsatOf
    ``BVS.Driver4.solve ``solve
  withCallback ``BVS.KTactic.bvKDecideGoal `Photon.Checked.checkGoal
    ``BVS.KTactic.proveUnsatOf `Photon.Checked.proveUnsatOf

/-- Prove a bit-vector goal using BVS's kernel-verified bitblaster and LRAT checker. -/
elab "bv_checked" config:Lean.Parser.Tactic.optConfig : tactic => do
  checkGoal (← getMainGoal) config
  replaceMainGoal []

end Photon.Checked
