import QMC
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m.getRoot != `QMC then continue
    for c in data.constants do
      if c.name.getRoot == `QMC && !c.name.isInternal then
        let kind := if c.isTheorem then "Theorem" else "Definition"
        logInfo m!"{m} {kind} {c.name}"
