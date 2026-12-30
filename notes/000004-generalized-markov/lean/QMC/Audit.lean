import QMC
import Lean.Util.CollectAxioms

/-!
Verify transitive axiom dependencies of every declaration belonging to a
project module, including private declarations and generated theorems.
The audit runs after the library has built and is not imported by it.
-/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : Array Name := #[]
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m.getRoot != `QMC then continue
    if m != `QMC then modules := modules + 1
    let mut nt : Nat := 0
    for c in data.constants do
      decls := decls + 1
      if c.isTheorem then
        nt := nt + 1
        thms := thms + 1
      if let .axiomInfo _ := c then
        throwError "Locally declared axiom {c.name}"
      let deps ← collectAxioms c.name
      for a in deps do
        unless allowed.contains a do
          throwError "Disallowed dependency {a} in {c.name}"
        if !seen.contains a then seen := seen.push a
    logInfo m!"PASS {m}  ({data.constants.size} declarations, {nt} theorem declarations)"
  if modules == 0 || thms == 0 then throwError "No library theorems found"
  logInfo m!"PASS  {modules} modules, {decls} declarations, {thms} theorem declarations"
  logInfo m!"Transitive axiom union  {seen}"
