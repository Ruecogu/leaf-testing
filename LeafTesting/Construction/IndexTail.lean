import LeafTesting.Construction.IndexCards

namespace C12.Original
open C12.Matrix Indexed

private theorem row_count (rs : List ℕ) (A : Mat) (k : ℕ) (s : List ℕ) :
    rowTail rs (fun _ ↦ 1) A k s = hits (fun i ↦ decide (k ≤ hits (A i) s)) rs := by
  unfold rowTail weighted hits indicator
  induction rs with
  | nil => simp
  | cons i rs ih =>
    simp [hits] at ih
    by_cases hi : k ≤ (s.filter (A i)).length <;> simp [hits,hi,ih,add_comm]

theorem index_tail {T k n : ℕ} (x : Fin (T^5) → Fin (T^3) → Bool) (A : Mat)
    (eq : ∀ (i : Fin (T^5)) (j : Fin (T^3)), A (i.val+1) (j.val+1) = x i j)
    (h : ¬ heavy k n (1/4^(2*k)) x) (s : List ℕ) (len : s.length ≤ n)
    (nd : s.Nodup) (sub : s ⊆ cols T) :
    4^(2*k)*rowTail (rows T) (fun _ ↦ 1) A k s ≤ T^5 := by
  let S := toFin (T^3) s
  let B := fun i : Fin (T^5) ↦ k ≤ (S.filter (fun j ↦ x i j = true)).card
  have cap : ((Finset.univ.filter B).card : ℝ) ≤ 1/4^(2*k)*↑(T^5 : ℕ) :=
    le_of_not_gt fun gt ↦ h ⟨S,(toFin_card nd sub).trans_le len,gt⟩
  have a (i : Fin (T^5)) :
      decide (k ≤ hits (A (i.val+1)) s) = decide (B i) := by
    rw [hit_card nd sub _ _ (eq i)]
  rw [row_count,hit_card (indices_nd _) (List.Subset.refl _) _ _ a,toFin_indices]
  simp only [decide_eq_true_eq]
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm] at cap
  exact_mod_cast cap

end C12.Original
