import LeafTesting.Integration.FourthPass
import LeafTesting.Pointwise.BerFew
import LeafTesting.Pointwise.BerPoint
import LeafTesting.Marginal.BerMarginal

namespace C12.Matrix.Ber
run_cmd do
  let base := [``C12.Original.bernoulli_table, ``tables, ``H, ``predict]
  let exclude := [``Marginal.V, ``Marginal.prop_marginal, ``Star.risk,
    ``Panels.exact_marginal, ``Panels.grouped, ``Panels.err]
  OriginAudit.check ``prop_few (base ++ [``Elim.prop_few]) exclude
  OriginAudit.check ``few_rule (base ++ [``prop_few]) exclude
  OriginAudit.check ``prop_point (base ++ [``point_lower, ``star_support, ``risk,
    ``Elim.point_general]) exclude
  OriginAudit.check ``point_upper (base ++ [``Elim.point_general]) exclude
  OriginAudit.check ``prop_marginal (base ++ [``V, ``D, ``marginal_lower,
    ``block_average, ``projected, ``block_density, ``exact_marginal, ``grouped,
    ``public_draw, ``single]) exclude

end C12.Matrix.Ber
