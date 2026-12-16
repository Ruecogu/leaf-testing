import LeafTesting.Integration.FifthPass
import LeafTesting.Integration.BerStatements

namespace C12.Matrix.Ber
run_cmd do
  let req := [``C12.Original.bernoulli_table, ``tables, ``H, ``predict, ``D]
  let excluded := [``Marginal.V, ``Marginal.D, ``Marginal.prop_marginal,
    ``Star.risk, ``Panels.exact_marginal, ``Panels.grouped, ``Panels.err]
  OriginAudit.check ``marginal_limsup
    (req ++ [``prop_marginal, ``V, ``marginal_lower, ``exact_marginal]) excluded
  OriginAudit.check ``point_uniform_D (req ++ [``point_upper]) excluded
  OriginAudit.check ``point_iid
    (req ++ [``point_lower, ``risk_eq_D, ``star_iid, ``learner_local]) excluded


end C12.Matrix.Ber
