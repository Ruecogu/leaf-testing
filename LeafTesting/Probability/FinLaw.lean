import LeafTesting.LowerBound.RealRate
namespace C12.Original
noncomputable section
open scoped Classical
structure Law (A : Type) [Fintype A] where
  w : A → ℝ
  nn : ∀ a, 0 ≤ w a
  norm : ∑ a, w a = 1
variable {A : Type} [Fintype A] (P : Law A)
def Law.avg (f : A → ℝ) := ∑ a, P.w a * f a
def Law.Pr (E : A → Prop) := P.avg (fun a => if E a then 1 else 0)
def iid (N : ℕ) : Law (Fin N → A) where
  w x := ∏ i, P.w (x i)
  nn x := Finset.prod_nonneg fun _ _ => P.nn _
  norm := by rw [← Fintype.prod_sum (fun (_ : Fin N) a => P.w a)]; simp [P.norm]
theorem iid_factor (N : ℕ) (f : Fin N → A → ℝ) :
    (iid P N).avg (fun x => ∏ i, f i (x i)) = ∏ i, P.avg (f i) := by
  unfold Law.avg
  rw [Fintype.prod_sum]
  simp [iid, Finset.prod_mul_distrib]
def coin (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) : Law Bool where
  w b := if b then p else 1-p
  nn b := by cases b <;> simp [lo,hi]
  norm := by simp
theorem Law.union_le {I : Type} (s : Finset I) (E : I → A → Prop) (F : A → Prop)
    (h : ∀ a, F a → ∃ i ∈ s, E i a) :
    P.Pr F ≤ ∑ i ∈ s, P.Pr (E i) := by
  unfold Law.Pr Law.avg
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (P.nn a)
  dsimp only
  split
  · next ha =>
      obtain ⟨i,hi,he⟩ := h a ha
      exact le_trans (by simp [he] : (1:ℝ) ≤ if E i a then 1 else 0)
        (Finset.single_le_sum (f := fun j => if E j a then (1:ℝ) else 0)
          (fun j _ => by split <;> norm_num) hi)
  · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
end
end C12.Original
