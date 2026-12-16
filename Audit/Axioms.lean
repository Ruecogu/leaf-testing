import LeafTesting
import Lean

/-! Check every safe declaration loaded from this library, including private lemmas.
    The verifier compares the emitted module inventory with the source tree. -/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let e ← getEnv
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let mut checked := 0
  for i in [:e.header.moduleNames.size] do
    let m := e.header.moduleNames[i]!
    unless (`LeafTesting).isPrefixOf m do continue
    IO.println s!"MODULE {m}"
    for n in e.header.moduleData[i]!.constNames do
      let some ci := e.find? n | throwError "missing declaration {n}"
      if let .axiomInfo _ := ci then throwError "project postulate {n}"
      if ci.isUnsafe || ci.isPartial then continue
      for a in ← collectAxioms n do
        unless allowed.contains a do throwError "{n} depends on unapproved postulate {a}"
      checked := checked + 1
  if checked == 0 then throwError "empty declaration inventory"
  IO.println s!"Checked {checked} safe declaration entries"
  IO.println "AXIOMS_OK"
