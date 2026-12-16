import LeafTesting.Integration.DCommon
import LeafTesting.Protocol.Examples
import LeafTesting.LowerBound.GoodPool

namespace C12.Matrix.Ber
run_cmd do
  let old := [``C12.Matrix.bandit_pool, ``C12.Matrix.bandit_arrival, ``C12.Regret.stored_labels,
    ``C12.Matrix.vc_dimension, ``C12.Matrix.regret_orders, ``C12.Side.feedback_factor,
    ``C12.Matrix.hindsight_gap]
  let same := [``tables, ``predict, ``Original.bernoulli_table]
  OriginAudit.check ``common_results (same ++ [``thm_pool, ``lem_table, ``cor_continuous, ``few_rule,
    ``Aux.via_ratio, ``exp_marginal_limsup, ``exp_point_D, ``point_legal_D, ``Elim.point_legal,
    ``stored_labels, ``bandit_pool, ``bandit_arrival]) old
  OriginAudit.check ``stored_labels (same ++ [``Stored.distinct_average]) old
  OriginAudit.check ``vc_dimension (same ++ [``dimension, ``Dim.vc_bounds]) old
  OriginAudit.check ``feedback_factor (same ++ [``cor_continuous]) old
  OriginAudit.check ``bandit_arrival (same ++ [``bandit_pool, ``at_start, ``paid_half, ``paid_sim,
    ``stream_eq, ``decode_meas, ``embed_cost_meas]) old
  OriginAudit.check ``Delayed.nonuniform (same ++ [``Delayed.upper, ``Delayed.delayed_cost,
    ``Delayed.schedule, ``Delayed.missed_support, ``risk_eq_D]) old
  OriginAudit.check ``eq_count (same ++ [``Elim.count_expectation, ``Adaptive.adaptive_loss]) old
  OriginAudit.check ``eq_fixed (same ++ [``good_row_average, ``Marginal.good_pool, ``good_rate]) old
  OriginAudit.check ``pure_bad_limit (same ++ [``pure_bad, ``bad_block]) old
  OriginAudit.check ``pure_bad (same ++ [``bad_block, ``Marginal.collision_sharp]) old

end C12.Matrix.Ber
