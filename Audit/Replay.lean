import Lean
import Lean.Replay
import Lean.Util.FoldConsts

open Lean

/-- Replay only the project declarations. External imports remain trusted inputs. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw <| IO.userError "expected module names"
  let mods := args.toArray.map String.toName
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut variants : Array (Array ConstantInfo) := #[]
  let mut outside : NameSet := {}
  for m in mods do
    let file ← findOLean m
    let parts ← readModuleDataParts #[file]
    let some (md,_) := parts[0]? | throw <| IO.userError "empty olean"
    for i in md.imports do
      unless mods.contains i.module do outside := outside.insert i.module
    for n in md.constNames, ci in md.constants do
      if n != ci.name then throw <| IO.userError s!"mismatched key {n}"
      if let .axiomInfo _ := ci then throw <| IO.userError s!"project postulate {n}"
      if let some prev := project[n]? then
        unless prev.type == ci.type do throw <| IO.userError s!"type conflict {n}"
        if prev != ci then
          let mut j := 0
          while j < variants.size && variants[j]!.any (·.name == n) do j := j+1
          if j == variants.size then variants := variants.push #[]
          variants := variants.modify j (·.push ci)
        continue
      project := project.insert n ci
  let imports := outside.toList.toArray.map (fun m => ({module := m} : Import))
  let base ← importModules imports {} 0
  for m in base.header.moduleNames do
    if mods.contains m then throw <| IO.userError s!"project module leaked into base {m}"
  let kernel ← base.toKernelEnv.replay project
  for round in variants do
    let mut alt := project
    for ci in round do alt := alt.insert ci.name ci
    let _ ← base.toKernelEnv.replay alt
    IO.println s!"ALT\t{round.size}"
  let mut total := 0
  for (n,ci) in project.toList do
    if !ci.isUnsafe && !ci.isPartial then
      unless (kernel.find? n).isSome do throw <| IO.userError s!"not replayed: {n}"
      total := total+1
  IO.println s!"REPLAY\t{mods.size}\t{project.size}\t{total}\t{base.header.moduleNames.size}"

