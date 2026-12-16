import LeafTesting.Construction.IndexCards
namespace C12.Original
open C12.Matrix

theorem index_rect {T : ℕ} (x : Fin (T^5) → Fin (T^3) → Bool) (A : Mat)
    (eq : ∀ (i : Fin (T^5)) (j : Fin (T^3)), A (i.val+1) (j.val+1) = x i j)
    (h : ¬ rect x) (u v : List Nat) :
    u.Nodup → u.length = 32 → v.Nodup → v.length = 16 → u ⊆ rows T → v ⊆ cols T →
      (∀ i ∈ u, ∀ j ∈ v, A i j = true) → False := by
  intro nu lu nv lv su sv all
  apply h
  refine ⟨toFin (T^5) u, (toFin_card nu su).trans lu,
    toFin (T^3) v, (toFin_card nv sv).trans lv, ?_⟩
  intro i hi j hj
  rw [← eq]
  exact all _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2

end C12.Original
