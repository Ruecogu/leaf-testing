import LeafTesting.Probability.Experiment
namespace C12.Matrix
open Sampling Adaptive

private theorem normalized_prod (js : List Nat) (g : Nat → Nat) (d : ℝ) :
    ((js.map g).prod : ℝ) / d^js.length = (js.map (fun j ↦ (g j : ℝ) / d)).prod := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons, List.prod_cons, Nat.cast_mul, List.length_cons, pow_succ',
      List.map_cons, List.prod_cons, ← ih, div_mul_div_comm]

theorem iid_probability (T : Nat) (ht : start ≤ T) (h : H) (B : Nat → X × Bool → Bool) :
    jointP T ht h B = ((List.range T).map (fun j ↦ oneP T ht h (B j))).prod := by
  unfold jointP volume oneP
  rw [iid_total (cols T) T (fun j c u ↦ if B j (pairAt ht h c u) then 1 else 0),
    ← mul_pow]
  simpa only [List.length_range] using normalized_prod (List.range T)
    (fun j ↦ total (cols T) (fun c ↦ sumFour (fun u ↦ if B j (pairAt ht h c u) then 1 else 0)))
    ((T:ℝ)^3*4)

theorem oneP_univ (T : Nat) (ht : start ≤ T) (h : H) :
    oneP T ht h (fun _ ↦ true) = 1 := by
  have t : 0 < T := lt_of_lt_of_le (by decide : 0 < start) ht
  unfold oneP
  rw [total_const, show (cols T).length = T^3 from indices_length _]
  have d : (T:ℝ)^3*4 ≠ 0 := by positivity
  norm_num [sumFour, d]

theorem jointP_univ (T : Nat) (ht : start ≤ T) (h : H) :
    jointP T ht h (fun _ _ ↦ true) = 1 := by
  rw [iid_probability]
  simp [oneP_univ]

end C12.Matrix
