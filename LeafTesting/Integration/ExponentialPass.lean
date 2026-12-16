import LeafTesting.Integration.ProtocolPass
import LeafTesting.Marginal.ExpFinal

namespace C12.Matrix.Ber
run_cmd do
  let common := [``tables, ``predict, ``D, ``Original.bernoulli_table, ``Original.measure_tail,
    ``Original.lower_tail]
  let exclude := [``Star.regular, ``Star.binary_moment, ``Star.divergence, ``Star.paid_bound,
    ``point_iid, ``point_lower, ``exp_point_iid, ``prop_point, ``Marginal.low_count,
    ``Marginal.soft_pool, ``block_average, ``eq_block, ``marginal_lower,
    ``prop_marginal, ``marginal_limsup]
  OriginAudit.check ``exp_marginal_limsup
    (common ++ [``V, ``direct_family, ``exp_marginal_lower, ``exp_block,
     ``select_good, ``good_mass, ``bad_block, ``all_rows, ``Original.row_low, ``Original.list_decay,
     ``Marginal.collision_sharp, ``good_row_average, ``good_hits, ``Marginal.good_pool,
     ``projected, ``exact_density]) exclude
  let point := common ++ [``pure_exp_point_iid, ``Star.star_miss_int, ``Star.zero_lower_int,
    ``Star.miss_vanish, ``Star.miss_limit, ``Star.miss_sum_limit, ``Star.count_law,
    ``Star.paid_sum, ``Star.no_probe_iff, ``risk_eq_D, ``star_support]
  OriginAudit.check ``exp_prop_point (point ++ [``Elim.point_general]) exclude
  OriginAudit.check ``exp_point_D (point ++ [``point_uniform_D]) exclude

end C12.Matrix.Ber
