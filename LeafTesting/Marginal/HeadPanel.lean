import LeafTesting.Marginal.DualCover
import LeafTesting.UpperBound.SharpCount

namespace C12.Panels
open C12.Matrix

theorem head_panel (xs : List X) (F : Finset X) (hF : ∀ x ∈ xs, x ∈ F) (ht : 0 < xs.length) :
    ∃ (N : ℕ) (b : Fin N → X → Bool), 2 ≤ N ∧ N ≤ 2^xs.length ∧
      Real.log N ≤ F.card * Real.log 2 ∧ ∀ h : H, ∃ i, ∀ x ∈ xs, b i x = predict h x := by
  classical
  let S := xs.toFinset
  have sub : S ⊆ F := fun x hx ↦ hF x (List.mem_toFinset.mp hx)
  have pos : 1 ≤ S.card := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs (List.ne_nil_of_length_pos ht)
    exact Finset.card_pos.mpr ⟨x,List.mem_toFinset.mpr hx⟩
  have card : Fintype.card (↥S → Bool) = 2^S.card := by simp
  let e := Fintype.equivFinOfCardEq card
  let b := fun (i : Fin (2^S.card)) (x : X) ↦ if hx : x ∈ S then e.symm i ⟨x,hx⟩ else false
  refine ⟨2^S.card,b,?_,?_,?_,?_⟩
  · simpa using Nat.pow_le_pow_right (by decide : 0 < 2) pos
  · exact Nat.pow_le_pow_right (by decide) (List.toFinset_card_le xs)
  · rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card sub))
      (Real.log_nonneg (by norm_num))
  · intro h
    refine ⟨e (fun y ↦ predict h y.val),?_⟩
    intro x hx
    have hs : x ∈ S := List.mem_toFinset.mpr hx
    simp [b,hs]

end C12.Panels
