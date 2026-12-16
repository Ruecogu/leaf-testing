import LeafTesting.Construction.SubsetProb
import Mathlib.Data.Nat.Choose.Bounds
namespace C12.Original
open scoped Classical

theorem rectangle_prob
    (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) (M D : ℕ) :
    (iid (iid (coin p lo hi) D) M).Pr (fun x => ∃ u : Finset (Fin M), u.card = 32 ∧
      ∃ v : Finset (Fin D), v.card = 16 ∧ ∀ i ∈ u, ∀ j ∈ v, x i j = true) ≤
        (D:ℝ)^16*M^32*p^512 := by
  let C := coin p lo hi
  let P := iid (iid C D) M
  let U := (Finset.univ : Finset (Fin M)).powersetCard 32
  let V := (Finset.univ : Finset (Fin D)).powersetCard 16
  let E := fun (v : Finset (Fin D)) (u : Finset (Fin M)) (x : Fin M → Fin D → Bool) ↦
    ∀ i ∈ u, ∀ j ∈ v, x i j = true
  let F := fun (v : Finset (Fin D)) (x : Fin M → Fin D → Bool) ↦
    ∃ u : Finset (Fin M), u.card = 32 ∧ E v u x
  have cp : C.Pr (fun b ↦ b = true) = p := by simp [Law.Pr, Law.avg, C, coin]
  have one (v) (hv : v ∈ V) (u) (hu : u ∈ U) : P.Pr (E v u) = p^512 := by
    have a := (Finset.mem_powersetCard.mp hv).2
    have b := (Finset.mem_powersetCard.mp hu).2
    unfold P E
    rw [all_on (iid C D) M u (fun row ↦ ∀ j ∈ v, row j = true),
      all_on C D v (fun b ↦ b = true), cp, a,b,← pow_mul]
  have col : (V.card:ℝ) ≤ (D:ℝ)^16 := by
    simp only [V, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.choose_le_pow D 16
  have row : (U.card:ℝ) ≤ (M:ℝ)^32 := by
    simp only [U, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.choose_le_pow M 32
  apply le_trans (P.union_le V F _ ?_)
  · calc
      _ ≤ ∑ _ ∈ V, (M:ℝ)^32*p^512 := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        apply le_trans (P.union_le U (E v) _ ?_)
        · rw [Finset.sum_congr rfl (one v hv), Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right row (by positivity)
        · rintro x ⟨u,hu,he⟩
          exact ⟨u,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hu⟩,he⟩
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_assoc ((D:ℝ)^16)]
        exact mul_le_mul_of_nonneg_right col (by positivity)
  · rintro x ⟨u,hu,v,hv,he⟩
    exact ⟨v,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hv⟩,u,hu,he⟩

end C12.Original
