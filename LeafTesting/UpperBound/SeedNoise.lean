import LeafTesting.UpperBound.GridNoise
import LeafTesting.UpperBound.SeedMeasure
namespace C12.Panels
open Original Protocol Empirical Adaptive Sampling

private theorem noise_bound {A : Type} [Fintype A] (P : Law A) (es : List Env)
    (f : A → Env → Nat) (g : Env → Nat) (B : ℝ)
    (h : ∀ e, P.avg (fun z ↦ (f z e : ℝ)) ≤ g e + B) :
    P.avg (fun z ↦ (total es (f z) : ℝ)) ≤ total es g + es.length * B := by
  induction es with
  | nil => simp [total, Law.avg]
  | cons e es ih =>
    have step := h e
    simp only [Law.avg,total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,
      Nat.cast_add,mul_add,Finset.sum_add_distrib] at step ih ⊢
    linarith only [step,ih]

theorem seed_noise {A : Type} [Fintype A] (P : Law A) (T : ℕ) (π : A → Policy)
    (r : ℕ → Bool) (B : ℝ) (h : ∀ y : ℕ → Bool,
      P.avg (fun z => (fixedLoss (List.range T) (π z) y:ℝ)) ≤ (errors (List.range T) r y:ℝ) + B) :
    P.avg (fun z => Elim.excess (List.range T) (π z) r) ≤ B := by
  let xs := List.range T
  let es := noiseList xs (fun _ ↦ 0)
  let f := fun z e ↦ Trace.learner r e (Adaptive.play xs (π z) r e)
  let g := fun e ↦ Trace.comparator r e xs
  have bound (e : Env) : P.avg (fun z ↦ (f z e : ℝ)) ≤ g e + B := by
    have a := h (labels r e)
    simp only [fixedLoss_eq] at a
    exact a
  have a := noise_bound P es f g B bound
  have len : (es.length:ℝ) = 4^xs.length := by unfold es; rw [noise_length]; push_cast; rfl
  rw [len] at a
  unfold es f g at a
  simp only [noise_total,Law.avg,xs] at a
  simp only [Law.avg,Elim.excess,← mul_div_assoc,← Finset.sum_div,mul_sub,
    Finset.sum_sub_distrib,← Finset.sum_mul,P.norm,one_mul]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [a]

end C12.Panels
