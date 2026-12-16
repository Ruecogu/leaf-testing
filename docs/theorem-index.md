# Theorem index

The [paper](https://zenodo.org/records/25238900) uses one class across horizons. The public API lives under `LeafTesting`. Internal names beginning with `C12` identify the definitions and proof terms used by that API.

## Public interface

| Result | Declaration |
|---|---|
| Theorem 1 | [`LeafTesting.pool_lower_bound`](../LeafTesting/Statements.lean#L20) |
| Corollary 2 | [`LeafTesting.main_corollary`](../LeafTesting/Statements.lean#L34) |
| Proposition 3 | [`LeafTesting.few_marked_inputs`](../LeafTesting/Statements.lean#L45) |
| Lemma 5 | [`LeafTesting.table_exists`](../LeafTesting/Statements.lean#L54) |
| Proposition 6 | [`LeafTesting.fixed_marginal`](../LeafTesting/Statements.lean#L66) |
| Proposition 7 | [`LeafTesting.pointwise_bound`](../LeafTesting/Statements.lean#L76) |
| Projected tail bound | [`LeafTesting.block_tail_bound`](../LeafTesting/Statements.lean#L99) |
| Lemma 4, alternative entry | [`LeafTesting.leaf_testing_via_cuts`](../LeafTesting/Probing/Main.lean#L22) |
| Lemma 4, alternative entry | [`LeafTesting.leaf_testing_via_ratio`](../LeafTesting/Probing/Main.lean#L26) |
| Lemma 4, alternative entry | [`LeafTesting.leaf_testing_via_leakage`](../LeafTesting/Probing/Main.lean#L30) |
| Lemma 4, alternative entry | [`LeafTesting.leaf_testing_via_fano`](../LeafTesting/Probing/Main.lean#L34) |
| Lemma 4 | [`LeafTesting.leaf_testing`](../LeafTesting/Probing/Main.lean#L38) |
| Joint construction | [`LeafTesting.joint_results`](../LeafTesting/Main.lean#L9) |

## Supporting results

B and A refer to lines in the paper’s body.tex and appendix.tex. The links open the corresponding Lean source. Internal declarations with the same name can occur in more than one module. For the fixed-set mean the two proofs have the same type, one via marginals and one via the probability of a singleton event.

| Paper location | Internal declaration |
|---|---|
| B100–112 thm:pool (1) | [`C12.Matrix.Ber.thm_pool`](../LeafTesting/LowerBound/BernoulliPool.lean#L87) |
| B134–151 cor:main | [`C12.Matrix.Ber.cor_continuous`](../LeafTesting/UpperBound/ContinuousCor.lean#L32) |
| B196–214 prop:few | [`C12.Matrix.Ber.few_rule`](../LeafTesting/Pointwise/BerFew.lean#L16) |
| B243–281 lem:probe (2) | [`C12.Aux.leaf_via_cuts`](../LeafTesting/Probing/LeafRoutes.lean#L55) |
| B319–375 lem:table (3) | [`C12.Matrix.Ber.lem_table`](../LeafTesting/LowerBound/BernoulliStatement.lean#L4) |
| B599–697 prop:marginal | [`C12.Matrix.Ber.exp_marginal_limsup`](../LeafTesting/Marginal/ExpFinal.lean#L22) |
| A8–75 prop:point | [`C12.Matrix.Ber.exp_prop_point`](../LeafTesting/Marginal/ExpFinal.lean#L50) |
| B243–281 parallel | [`C12.Probe.lem_probe`](../LeafTesting/Probing/ProbeTheorem.lean#L36) |
| B698–712 | [`C12.Shared.individual_online`](../LeafTesting/UpperBound/SharedExpert.lean#L29) |
| A8–75 D | [`C12.Matrix.Ber.exp_point_D`](../LeafTesting/Marginal/ExpFinal.lean#L72) |
| B+A | [`C12.Matrix.Ber.common_results`](../LeafTesting/Integration/DCommon.lean#L110) |
| B182–187 | [`C12.Matrix.Ber.stored_labels`](../LeafTesting/Dimension/DClass.lean#L143) |
| B178–187 | [`C12.Matrix.Ber.vc_dimension`](../LeafTesting/Dimension/DClass.lean#L163) |
| B23–32 | [`C12.Matrix.Ber.regret_orders`](../LeafTesting/Dimension/DClass.lean#L171) |
| B23–32 full feedback conditional | [`C12.Matrix.Ber.feedback_factor`](../LeafTesting/Dimension/DClass.lean#L212) |
| B114–119 | [`C12.Matrix.Ber.hindsight_gap`](../LeafTesting/Dimension/DClass.lean#L234) |
| B526–540 pool | [`C12.Matrix.Ber.bandit_pool`](../LeafTesting/Bandit/DBandFinal.lean#L66) |
| B526–540 arrival | [`C12.Matrix.Ber.bandit_arrival`](../LeafTesting/Bandit/DBandFinal.lean#L86) |
| B529–536 | [`C12.Matrix.Ber.paid_half`](../LeafTesting/Bandit/DBandPath.lean#L92) |
| B698–712 family | [`C12.Shared.prior_family`](../LeafTesting/Protocol/DPolicyOnline.lean#L19) |
| A8–43 measurable | [`C12.Elim.point_legal`](../LeafTesting/Pointwise/DPolicyPoint.lean#L47) |
| A8–43 D | [`C12.Matrix.Ber.point_legal_D`](../LeafTesting/Pointwise/DPolicyBer.lean#L16) |
| B714–720 | [`C12.Matrix.Ber.Delayed.nonuniform`](../LeafTesting/Pointwise/DNonuniform.lean#L53) |
| B56–58 | [`C12.Original.fixed_mean`](../LeafTesting/Probability/DCount.lean#L9) |
| B391–405 | [`C12.Original.row_binomial`](../LeafTesting/Probability/DCount.lean#L81) |
| B649–665 | [`C12.Matrix.Ber.row_statistics`](../LeafTesting/Marginal/DCollision.lean#L81) |
| B649–665 collision | [`C12.Matrix.Ber.mixed_collision`](../LeafTesting/Marginal/DCollision.lean#L68) |
| B205–213 | [`C12.Elim.single_input_bound`](../LeafTesting/LowerBound/DLossInput.lean#L99) |
| B165–176 | [`C12.Elim.zero_comparator`](../LeafTesting/LowerBound/DLossMean.lean#L36) |
| A39–43 | [`C12.Elim.zero_expectation`](../LeafTesting/LowerBound/DLossMean.lean#L23) |
| B415–425 | [`C12.Elim.fresh_probe`](../LeafTesting/LowerBound/DLossMean.lean#L86) |
| B391–405 (4) | [`C12.Matrix.Ber.pure_bad`](../LeafTesting/Marginal/DCollision.lean#L52) |
| B407–425 (5) | [`C12.Matrix.Ber.eq_count`](../LeafTesting/Probability/DConditional.lean#L37) |
| B427–448 (6) | [`C12.Matrix.Ber.eq_fixed`](../LeafTesting/Probability/DConditional.lean#L49) |
| B56–58 table | [`C12.Matrix.Ber.table_mean`](../LeafTesting/LowerBound/DDetails.lean#L8) |
| B391–405 limit | [`C12.Matrix.Ber.pure_bad_limit`](../LeafTesting/LowerBound/DDetails.lean#L38) |
| B165–176 linear | [`C12.Matrix.Ber.zero_linear`](../LeafTesting/LowerBound/DDetails.lean#L23) |
| B293–305 | [`C12.Probe.random_operational`](../LeafTesting/Information/RandomDecoder.lean#L28) |
| B307–315 | [`C12.Probe.chen_bound`](../LeafTesting/Information/ChenGate.lean#L58) |
| B307–315 | [`C12.Probe.binary_dpi`](../LeafTesting/Information/FanoDPI.lean#L51) |
| B641–681 (7) | [`C12.Matrix.Ber.exp_block`](../LeafTesting/Marginal/ExpBlock.lean#L40) |
| B609–612 | [`C12.Matrix.Ber.exp_no_sqrt`](../LeafTesting/Marginal/ExpFinal.lean#L45) |
| B100–112 | [`C12.Matrix.Ber.at_start`](../LeafTesting/LowerBound/BernoulliStatement.lean#L21) |
| B427–448 B667–681 | [`C12.Matrix.Ber.good_row_average`](../LeafTesting/Marginal/ExpBlock.lean#L7) |
| B377–387 | [`C12.Matrix.Ber.dimension`](../LeafTesting/Construction/BernoulliClass.lean#L26) |
| B615–639 | [`C12.Matrix.Ber.direct_family`](../LeafTesting/Marginal/Representative.lean#L46) |
| B628–639 | [`C12.Matrix.Ber.direct_empirical`](../LeafTesting/Integration/ProtocolPass.lean#L5) |
| B461–473 | [`C12.Matrix.Ber.fixed_average`](../LeafTesting/LowerBound/BernoulliRegret.lean#L34) |
| A45–75 | [`C12.Matrix.Ber.pure_exp_point_iid`](../LeafTesting/Pointwise/PureExpPoint.lean#L126) |
| A8–43 | [`C12.Matrix.Ber.D_eq_iidD`](../LeafTesting/Pointwise/DPolicyBer.lean#L7) |
| B196–214 general | [`C12.Elim.prop_few`](../LeafTesting/Pointwise/Few.lean#L8) |
| B215–223 | [`C12.Elim.sparse_exclude`](../LeafTesting/Pointwise/SparseExclude.lean#L9) |
| B12–17 | [`C12.Matrix.paired_counts`](../LeafTesting/Protocol/Examples.lean#L6) |
| B114–119 | [`C12.Matrix.sorting_dependence`](../LeafTesting/Bandit/Arrival.lean#L63) |
| B114–119 | [`C12.Side.bayes`](../LeafTesting/Protocol/SideFacts.lean#L7) |
| B542–555 | [`C12.Side.blocks`](../LeafTesting/Protocol/SideFacts.lean#L32) |
| B542–555 | [`C12.Side.one_per_block`](../LeafTesting/Protocol/SideFacts.lean#L42) |
| B325–332 | [`C12.Matrix.k_over_pT`](../LeafTesting/Protocol/Orders.lean#L45) |
| B348–374 | [`C12.Original.bernoulli_table`](../LeafTesting/Construction/BernoulliTable.lean#L8) |
| B365–368 | [`C12.Original.entropy_limit`](../LeafTesting/Construction/EntropyLimit.lean#L5) |
| B365–368 | [`C12.Original.entropy_order`](../LeafTesting/Construction/EntropyOrder.lean#L5) |
| B479–483 | [`C12.Upper.sharp_count`](../LeafTesting/UpperBound/SharpCount.lean#L5) |
| A56–67 | [`C12.Star.star_miss_int`](../LeafTesting/Pointwise/PureExpPoint.lean#L101) |
| A67–75 | [`C12.Star.miss_sum_limit`](../LeafTesting/Pointwise/ExpPoint.lean#L26) |
| B252–280 | [`C12.Aux.cut_win`](../LeafTesting/Probing/LeafCut.lean#L23) |
| B252–280 | [`C12.Aux.cut_spec`](../LeafTesting/Probing/LeafCut.lean#L54) |
| B252–280 | [`C12.Aux.cut_complete`](../LeafTesting/Probing/LeafExact.lean#L7) |
| B252–280 | [`C12.Aux.cut_tape`](../LeafTesting/Probing/LeafCut.lean#L40) |
| B252–280 | [`C12.Aux.cut_partition`](../LeafTesting/Probing/LeafCut.lean#L98) |
| B252–280 | [`C12.Aux.cut_bound`](../LeafTesting/Probing/LeafCut.lean#L88) |
| B252–280 | [`C12.Aux.cut_sum`](../LeafTesting/Probing/LeafCut.lean#L114) |
| B252–280 | [`C12.Aux.factor_at_cut`](../LeafTesting/Probing/LeafExact.lean#L42) |
| B252–280 | [`C12.Aux.tip_exact`](../LeafTesting/Probing/LeafExact.lean#L73) |
| B252–280 | [`C12.Aux.leaf_row`](../LeafTesting/Probing/LeafCut.lean#L122) |
| B284–292 | [`C12.Aux.leaf_drive_eq`](../LeafTesting/Information/LeafSwitch.lean#L40) |
| B284–292 | [`C12.Aux.leaf_tape_law`](../LeafTesting/Information/LeafSwitch.lean#L65) |
| B284–292 | [`C12.Aux.leaf_coupled_win`](../LeafTesting/Information/LeafSwitch.lean#L72) |
| B284–292 | [`C12.Aux.leaf_switch_preserves`](../LeafTesting/Information/LeafSwitch.lean#L103) |
| B284–292 | [`C12.Aux.leaf_coupled_event`](../LeafTesting/Information/LeafSwitch.lean#L108) |
| B284–292 | [`C12.Aux.leaf_likelihood`](../LeafTesting/Information/LeafSwitch.lean#L114) |
| B284–292 | [`C12.Aux.leaf_path_event_ratio`](../LeafTesting/Information/LeafSwitch.lean#L125) |
| B284–292 | [`C12.Aux.leaf_via_ratio`](../LeafTesting/Probing/LeafRoutes.lean#L36) |
| B294–304 | [`C12.Aux.leaf_output_win`](../LeafTesting/Information/LeafLeak.lean#L10) |
| B294–304 | [`C12.Aux.leaf_set_event`](../LeafTesting/Information/LeafLeak.lean#L20) |
| B294–304 | [`C12.Aux.leaf_set_leak`](../LeafTesting/Information/LeafLeak.lean#L26) |
| B294–304 | [`C12.Aux.leaf_leak_route`](../LeafTesting/Information/LeafLeak.lean#L55) |
| B294–304 | [`C12.Aux.leaf_via_leakage`](../LeafTesting/Probing/LeafRoutes.lean#L48) |
| B306–315 | [`C12.Aux.leaf_transcript_event`](../LeafTesting/Information/LeafFano.lean#L12) |
| B306–315 | [`C12.Aux.leaf_transcript_fano`](../LeafTesting/Information/LeafFano.lean#L22) |
| B306–315 | [`C12.Aux.leaf_strict_gate`](../LeafTesting/Integration/LeafRelease.lean#L7) |
| B306–315 | [`C12.Aux.leaf_fano_edges`](../LeafTesting/Information/LeafFano.lean#L64) |
| B306–315 | [`C12.Aux.leaf_fano_route`](../LeafTesting/Information/LeafFano.lean#L57) |
| B306–315 | [`C12.Aux.leaf_via_fano`](../LeafTesting/Probing/LeafRoutes.lean#L51) |
| B316–317 | [`C12.Aux.leaf_boundary`](../LeafTesting/Integration/LeafRelease.lean#L20) |
| B249–281 | [`C12.Aux.actual_full`](../LeafTesting/Information/FullFeedback.lean#L12) |
| B249–281 | [`C12.Aux.leaf_restore`](../LeafTesting/Probing/LeafRoutes.lean#L22) |
| B428–432 B667–672 | [`C12.Matrix.Ber.row_score`](../LeafTesting/LowerBound/LeafBlock.lean#L15) |
| B428–432 B667–672 | [`C12.Matrix.Ber.leaf_block`](../LeafTesting/LowerBound/LeafBlock.lean#L27) |
| B+A | [`C12.Matrix.Ber.release7`](../LeafTesting/Integration/LeafRelease.lean#L34) |
