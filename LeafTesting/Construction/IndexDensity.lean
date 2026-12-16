import LeafTesting.Construction.IndexCards
import LeafTesting.Construction.TrialParams

namespace C12.Original
open C12.Matrix

theorem index_density {T n : ℕ} (p : ℝ) (fl : (n:ℝ) ≤ p*T)
    (x : Fin (T^5) → Fin (T^3) → Bool) (A : Mat)
    (eq : ∀ (i : Fin (T^5)) (j : Fin (T^3)), A (i.val+1) (j.val+1) = x i j)
    (h : ¬ sparse p x) (i : ℕ) (hi : i ∈ rows T) :
    3*p*(T:ℝ)^3/4 ≤ hits (A i) (cols T) ∧
    3*n*(cols T).length ≤ 4*T*hits (A i) (cols T) := by
  obtain ⟨lo,up⟩ := (mem_indices i (T^5)).mp hi
  let a : Fin (T^5) := ⟨i-1,by omega⟩
  have ia : a.val+1 = i := Nat.sub_add_cancel lo
  have hit := hit_card (indices_nd (T^3)) (fun _ hj ↦ hj) (A i) (x a)
    (fun j ↦ by rw [← ia]; exact eq a j)
  rw [toFin_indices] at hit
  have density : 3*p*(T:ℝ)^3/4 ≤ hits (A i) (cols T) := by
    rw [cols, hit, ← Nat.cast_pow]
    exact le_of_not_gt (fun bad ↦ h ⟨a,bad⟩)
  refine ⟨density,?_⟩
  have size : ((cols T).length:ℝ) = (T:ℝ)^3 := by rw [cols,indices_length,Nat.cast_pow]
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_mul,Nat.cast_ofNat,size]
  linarith only [mul_le_mul_of_nonneg_right fl (by positivity : 0 ≤ (T:ℝ)^3),
    mul_le_mul_of_nonneg_left density (Nat.cast_nonneg T)]

end C12.Original
