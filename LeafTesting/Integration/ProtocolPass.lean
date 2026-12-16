import LeafTesting.Integration.OnlinePass
import LeafTesting.UpperBound.ContinuousCor
namespace C12.Matrix.Ber
open MeasureTheory Empirical
theorem direct_empirical {T d : ℕ} (G : (Fin T → X) → Panels.Draw)
    (ok : ∀ s, Fits d s (G s)) (x : ℕ → X) (y : ℕ → Bool) :
    (∫ z, single T (direct G z) (x,y) ∂Shared.coin) ≤
      Panels.paperEnvelope d T (fun j ↦ x j) := by
  obtain ⟨hi,b⟩ := direct_score G ok x y (best predict x (List.range T) y)
  unfold single
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  exact b

run_cmd do
  OriginAudit.check ``cor_continuous
    [``tables,``C12.Original.bernoulli_table,``predict,``fixed_average,``tips_best,
     ``Shared.online_risk,``Shared.legal,``Shared.visible,``Shared.ask_meas,``Shared.shared,
     ``Shared.coin,``Shared.feed,``path_tuned,``Experts.recovered_finite,``Experts.path_energy,``Experts.path_average,``Upper.sharp_count,``sharp_rate]
    [``grid_risk,``online_bound,``cor_main,``Upper.gridAvg]
end C12.Matrix.Ber
