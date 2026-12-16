import LeafTesting.LowerBound.PoolTheorem

namespace C12.Star
open Filter

theorem star_limit (D : Nat → Nat → ℝ) (Z : Nat → ℝ) (u : Nat → ℝ) (P : Nat → Nat → ℝ)
    (up : ∀ i, 0 < u i)
    (sub : ∀ i, Tendsto (fun T => D i T / T) atTop (nhds 0))
    (b : ∀ i T : Nat, 1 ≤ (T:ℝ)*u i →
      (T:ℝ)*u i ≤ D i T + 4*(T:ℝ)*u i*P i T +
        ((T:ℝ)*u i + ((T:ℝ)*u i)^2)/(4*(T:ℝ)*u i))
    (s : ∀ J T, ∑ i ∈ Finset.range J, P i T ≤ 2*Z T) : Tendsto Z atTop atTop := by
  have lower (i : Nat) : ∀ᶠ T in atTop, (1:ℝ)/16 ≤ P i T := by
    have ui := up i
    obtain ⟨m,hm⟩ := exists_nat_gt (1/u i)
    filter_upwards [eventually_ge_atTop m, (sub i).eventually
      (gt_mem_nhds (show (0:ℝ) < u i/4 by positivity))] with T hT hD
    have hu : 1 < (T:ℝ)*u i := (div_lt_iff₀ ui).mp (hm.trans_le (Nat.cast_le.mpr hT))
    have tp : 0 < (T:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (T:ℝ)*u i) ui.le
    have d := (div_lt_iff₀ tp).mp (show D i T / T < u i/4 from hD)
    have err : ((T:ℝ)*u i + ((T:ℝ)*u i)^2)/(4*(T:ℝ)*u i) ≤ (T:ℝ)*u i/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [hu, mul_le_mul_of_nonneg_left hu.le (by positivity : 0 ≤ (T:ℝ)*u i)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (T:ℝ)*u i)
    linarith only [b i T hu.le, err, d]
  apply tendsto_atTop.2
  intro x
  obtain ⟨J,hJ⟩ := exists_nat_gt (32*x)
  have all : ∀ᶠ T in atTop, ∀ i ∈ Finset.range J, (1:ℝ)/16 ≤ P i T :=
    (eventually_all_finset (Finset.range J)).mpr (fun i _ ↦ lower i)
  filter_upwards [all] with T hT
  have a := Finset.sum_le_sum hT
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a
  linarith only [hJ,a,s J T]

end C12.Star
