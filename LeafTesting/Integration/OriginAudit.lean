import LeafTesting.LowerBound.BernoulliStatement
import LeafTesting.UpperBound.BernoulliCor
import Lean.Util.FoldConsts

namespace C12.OriginAudit
open Lean Elab Command

/-- Traverse the type and value (including opaque proofs) of every reached
    project or private declaration. No conclusions about unreferenced imports. -/
def check (root : Name) (required : List Name) (extraForbidden : List Name := []) :
    CommandElabM Unit := do
  let env ← getEnv
  let forbidden := [`C12.Matrix.tables, `C12.Matrix.selected, `C12.Matrix.thm_pool,
    `C12.Matrix.lemma_table, `C12.Matrix.dimension, `C12.Matrix.coin_lower,
    `C12.Matrix.initial_law, `C12.Matrix.cor_main, `C12.Matrix.available, `C12.Matrix.predict,
    `C12.Matrix.Qualifies, `C12.Matrix.fixed_average, `C12.Regret.value,
    `C12.Upper.online_bound, `C12.Matrix.lem_table] ++ extraForbidden
  let mut seen : NameSet := {}
  let mut pending : List (Name × List Name) := [(root, [])]
  while !pending.isEmpty do
    let (n, path) := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throwError "missing declaration {n}"
    if required.contains n then
      logInfo m!"dependency path: {(n :: path).reverse}"
    if forbidden.contains n then
      throwError "old witness reached: {(n :: path).reverse}"
    for dep in info.getUsedConstantsAsSet do
      if (`C12).isPrefixOf dep || (`_private).isPrefixOf dep then
        pending := (dep, n :: path) :: pending
  for n in required do
    unless seen.contains n do throwError "{root} does not reach {n}"
  logInfo m!"{root}: checked {seen.toList.length} declarations, reached {required}, excluded {forbidden}"

run_cmd do
  check ``C12.Matrix.Ber.thm_pool
    [``C12.Original.bernoulli_table, ``C12.Matrix.Ber.tables, ``C12.Matrix.Ber.dimension,
     ``C12.Matrix.Ber.exact_table, ``C12.Matrix.Ber.selected,
     ``C12.Matrix.Ber.coin_lower, ``C12.Matrix.Ber.initial_law,
     ``C12.Matrix.Ber.row_average, ``C12.Original.index_density, ``C12.Original.index_tail,
     ``C12.Original.index_rect]
  check ``C12.Matrix.Ber.cor_main
    [``C12.Original.bernoulli_table, ``C12.Matrix.Ber.tables, ``C12.Matrix.Ber.dimension,
     ``C12.Matrix.Ber.fixed_average, ``C12.Matrix.Ber.online_bound, ``C12.Matrix.Ber.value,
     ``C12.Matrix.Ber.play_path, ``C12.Matrix.Ber.tips_best]
  check ``C12.Matrix.Ber.lem_table
    [``C12.Original.bernoulli_table, ``C12.Matrix.Ber.tables, ``C12.Matrix.Ber.exact_table]

end C12.OriginAudit
