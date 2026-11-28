import Lean
import Duplex

open Lean Elab Command

-- Check the complete transitive dependency closure of each exported theorem.
run_cmd do
  let env ← getEnv
  for project in [`Photon, `Duplex] do
    let mut count : Nat := 0
    for (name, info) in env.constants.toList do
      unless project.isPrefixOf name && info.isTheorem do continue
      count := count + 1
      for dep in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
          throwError "Unexpected axiom {dep} in {name}"
    if count == 0 then throwError "Missing theorem inventory for {project}"
    logInfo m!"Audited {count} theorem declarations in {project}"
