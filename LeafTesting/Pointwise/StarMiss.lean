import LeafTesting.Pointwise.StarCountLaw
import LeafTesting.Probability.MeasureTail
namespace C12.Star
open Protocol Adaptive C12.Matrix Probe MeasureTheory Original
theorem star_miss {Ω : Type} [MeasurableSpace Ω] (T : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : (Fin T → Nat) → Ω → Policy)
    (hp : ∀ s, DecisionFibers (fun p ↦ MeasurableSet {ω | p ω}) (π s))
    (i : ℕ) (ht : 0 < T) :
    let P := joint T μ
    let a := experiment T extIndex π
    let m := T*geom.real {i}
    P.real (miss T a i) ≤ 2*(∫ w, charge T a (mark a i) w ∂P)/m + Real.exp (-m/8) := by
  intro P a m
  let : IsProbabilityMeasure (joint T μ) := mix_prob _ (ne _) (trialLaw μ geom T)
  have hu : 0 < geom.real {i} := by rw [geom_point]; positivity
  refine (miss_bound (regular T μ π hp) i ht hu (probe_meas T π hp i) (count_meas T π i)).trans
    (add_le_add le_rfl ?_)
  rw [count_law]
  have q := measure_tail geom T (fun j => decide (i = j)) (1/2) (by norm_num)
  have e : {x | decide (i = x) = true} = ({i} : Set ℕ) := by ext x; simp [eq_comm]
  dsimp only at q
  rw [e,show (1-1/2)*geom.real {i}*T = m/2 by unfold m; ring,
    show -geom.real {i}*T*(1/2)^2/2 = -m/8 by unfold m; ring] at q
  exact q
end C12.Star
