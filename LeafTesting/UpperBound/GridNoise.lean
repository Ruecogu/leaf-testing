import LeafTesting.Marginal.Dual
namespace C12.Dual
open Upper Protocol Empirical C12.Matrix Sampling Adaptive

private theorem sum_plus {α : Type} (l : List α) (f g : α → ℝ) :
    rs l (fun x ↦ f x + g x) = rs l f + rs l g := by
  induction l with
  | nil => simp [rs]
  | cons x xs ih =>
    simp only [rs, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

private theorem sum_fixed {α : Type} (l : List α) (a : ℝ) :
    rs l (fun _ ↦ a) = l.length * a := by
  induction l with
  | nil => simp [rs]
  | cons x xs ih =>
    simp only [rs, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [ih]; ring

private theorem aggregate_noise (ls : List (List Nat)) (es : List Env)
    (f : List Nat → Env → Nat) (g : Env → Nat) (V B : ℝ)
    (pos : 0 < V) (h : ∀ e, rs ls (fun l ↦ (f l e : ℝ)) ≤ (g e + B) * ls.length) :
    rs ls (fun l ↦ ((total es (f l) : ℝ) - total es g) / V) ≤
      es.length * B * ls.length / V := by
  induction es with
  | nil => simp [total, sum_fixed]
  | cons e es ih =>
    have split (l : List Nat) :
        ((total (e::es) (f l) : ℝ) - total (e::es) g) / V =
        ((f l e : ℝ) - g e) / V + ((total es (f l) : ℝ) - total es g) / V := by
      simp only [total,List.map_cons,List.sum_cons,Nat.cast_add]
      ring
    have step : rs ls (fun l ↦ ((f l e : ℝ) - g e) / V) ≤ B * ls.length / V := by
      rw [rs_diff ls (fun l ↦ f l e) (fun _ ↦ g e), ← rs_cast, total_const,
        Nat.cast_mul]
      apply div_le_div_of_nonneg_right _ pos.le
      linarith only [h e]
    simp only [split,sum_plus,List.length_cons,Nat.cast_succ]
    exact (add_le_add step ih).trans (le_of_eq (by ring))

theorem grid_noise (T : Nat) (ht : 0<T) (π : List Nat → Policy) (r : Nat → Bool)
    (B : ℝ) (h : ∀ y : Nat → Bool, gridAvg T T (fun l => (fixedLoss (List.range T) (π l) y:ℝ)) ≤
      (errors (List.range T) r y:ℝ) + B) :
    gridAvg T T (fun l => Elim.excess (List.range T) (π l) r) ≤ B := by
  let xs := List.range T
  let ls := draws xs T
  let es := noiseList xs (fun _ ↦ 0)
  have lp : (0:ℝ) < ls.length := by unfold ls xs; rw [draws_length,List.length_range]; positivity
  have vp : (0:ℝ) < 4^xs.length := by positivity
  let f := fun l e ↦ Trace.learner r e (play xs (π l) r e)
  let g := fun e ↦ Trace.comparator r e xs
  have bound (e : Env) : rs ls (fun l ↦ (f l e : ℝ)) ≤ (g e + B)*ls.length := by
    have a := (div_le_iff₀ lp).mp (h (labels r e))
    simp only [fixedLoss_eq] at a
    exact a
  have a := aggregate_noise ls es f g _ B vp bound
  have len : (es.length:ℝ) = 4^xs.length := by unfold es; rw [noise_length]; push_cast; rfl
  rw [len, mul_assoc, mul_div_cancel_left₀ _ vp.ne'] at a
  unfold gridAvg
  apply (div_le_iff₀ lp).mpr
  unfold es f g at a
  simp only [noise_total] at a
  exact a

end C12.Dual
