import LeafTesting.Probability.FinLaw
namespace C12.Original
open Finset
variable {A : Type} [Fintype A] (P : Law A)
theorem small_union (D n : ℕ) (hd : 1 ≤ D) (E : Finset (Fin D) → A → Prop)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ s, s.card ≤ n → P.Pr (E s) ≤ r) :
    P.Pr (fun x => ∃ s, s.card ≤ n ∧ E s x) ≤ ((n:ℝ)+1)*D^n*r := by
  let F := fun j x => ∃ s : Finset (Fin D), s.card = j ∧ E s x
  refine le_trans (P.union_le (range (n+1)) F _ ?_) ?_
  · rintro x ⟨s,hs,he⟩
    exact ⟨s.card,mem_range.mpr (by omega),s,rfl,he⟩
  rw [mul_assoc]
  suffices ∀ j ∈ range (n+1), P.Pr (F j) ≤ (D:ℝ)^n*r by
    simpa using sum_le_card_nsmul (range (n+1)) (fun j => P.Pr (F j)) _ this
  intro j hj
  have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
  let S := powersetCard j (univ : Finset (Fin D))
  refine le_trans (P.union_le S E _ ?_) ?_
  · rintro x ⟨s,hs,he⟩
    exact ⟨s,mem_powersetCard.mpr ⟨subset_univ _,hs⟩,he⟩
  have hs : S.card ≤ D^n := by
    simp only [S,card_powersetCard,card_univ,Fintype.card_fin]
    exact (Nat.choose_le_pow D j).trans (Nat.pow_le_pow_right hd hjn)
  refine le_trans (sum_le_card_nsmul S _ r (fun s h' =>
    h s ((mem_powersetCard.mp h').2.le.trans hjn))) ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hr

theorem good_exists (E F G : A → Prop) (h : P.Pr E + P.Pr F + P.Pr G < 1) :
    ∃ x, 0 < P.w x ∧ ¬ E x ∧ ¬ F x ∧ ¬ G x := by
  classical
  by_contra! hn
  apply h.not_ge
  rw [← P.norm]
  unfold Law.Pr Law.avg
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hx := P.nn x
  by_cases hw : 0 < P.w x
  · specialize hn x hw
    dsimp only
    split_ifs <;> first | linarith | tauto
  · simp [le_antisymm (not_lt.mp hw) hx]
end C12.Original
