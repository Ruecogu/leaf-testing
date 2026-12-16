import LeafTesting
import Lean

/-! Check named proof paths through the imported library. Edges include both types and
    proof terms. This is a regression test for provenance, not a test of mathematical
    equivalence between two formulations. -/

open Lean Elab Command

private def checkPath (root : Name) (required forbidden : List Name) : CommandElabM Unit := do
  let e ← getEnv
  let some (.thmInfo _) := e.find? root | throwError "expected a theorem {root}"
  let mut seen : NameSet := {}
  let mut todo := [root]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := e.find? n | throwError "missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then throwError "{root} reaches non-safe declaration {n}"
    if forbidden.contains n then throwError "{root} reaches forbidden declaration {n}"
    for k in ci.getUsedConstantsAsSet do
      if let some idx := e.getModuleIdxFor? k then
        if (`LeafTesting).isPrefixOf e.header.moduleNames[idx.toNat]! then
          todo := k :: todo
  for k in required do
    unless seen.contains k do throwError "{root} does not reach {k}"
  IO.println s!"PROOF {root}"

open LeafTesting C12.Matrix.Ber C12.Aux in
set_option maxHeartbeats 0 in
run_cmd do
  let old := [`C12.Matrix.tables, `C12.Matrix.predict]
  checkPath ``pool_lower_bound [``thm_pool, ``tables, ``dimension] old
  checkPath ``main_corollary [``cor_continuous, ``tables, ``value] old
  checkPath ``few_marked_inputs [``few_rule, ``tables] old
  checkPath ``table_exists [``lem_table, ``exact_table, ``tables] old
  checkPath ``fixed_marginal [``exp_marginal_limsup, ``projected, ``tables] old
  checkPath ``pointwise_bound [``exp_prop_point, ``tables] old
  checkPath ``joint_results [``release7, ``common_results, ``leaf_via_cuts] old
  checkPath ``block_tail_bound [``leaf_block, ``projected, ``exact_table, ``leaf_via_cuts] old
  let shortcuts := [`C12.Probe.lem_probe, `C12.Aux.via_ratio, `C12.Aux.via_leakage,
    `C12.Aux.via_fano]
  checkPath ``leaf_testing [``leaf_via_cuts, ``cut_partition] shortcuts
  checkPath ``leaf_testing_via_cuts [``leaf_via_cuts, ``cut_partition, ``leaf_restore] shortcuts
  checkPath ``leaf_testing_via_ratio [``leaf_via_ratio, ``leaf_path_event_ratio, ``leaf_restore] shortcuts
  checkPath ``leaf_testing_via_leakage [``leaf_via_leakage, ``leaf_set_leak, ``leaf_restore] shortcuts
  checkPath ``leaf_testing_via_fano [``leaf_via_fano, ``leaf_transcript_fano, ``leaf_restore] shortcuts
  IO.println "DEPENDENCIES_OK"
