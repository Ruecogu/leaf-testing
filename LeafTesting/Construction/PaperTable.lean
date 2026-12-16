import LeafTesting.LowerBound.RealRate
import Mathlib.Tactic.FieldSimp
namespace C12.Matrix
open Indexed
theorem lem_table (T : Nat) (ht : start ≤ T) :
    let k := ⌈Real.logb 4 (T : ℝ)⌉₊
    let p := Real.sqrt ((k:ℝ)/T) / 16
    let n := ⌊p*T⌋₊
    (∀ i ∈ rows T, 3*p*(T:ℝ)^3/4 ≤ (hits (tables T i) (cols T):ℝ)) ∧
    (∀ s : List Nat, s.length ≤ n → s.Nodup → s ⊆ cols T →
       (rowTail (rows T) (fun _ ↦ 1) (tables T) k s:ℝ)/(T:ℝ)^5 ≤ 1/4^(2*k)) ∧
    (∀ u v : List Nat, u.Nodup → u.length = 32 → v.Nodup → v.length = 16 →
      u ⊆ rows T → v ⊆ cols T → (∀ i ∈ u, ∀ j ∈ v, tables T i j = true) → False) := by
  obtain ⟨k,n,r,_,q⟩ := selected T ht
  have tp : 0 < (T:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < start) ht)
  dsimp only
  rw [real_k r]
  let p := Real.sqrt ((k:ℝ)/T) / 16
  have pp : 0 ≤ p := by unfold p; positivity
  have sq : (p*T)^2 = (T:ℝ)*k/256 := by
    unfold p
    rw [mul_pow,div_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have fl : 256*(n:ℝ)^2 ≤ (T:ℝ)*k := by exact_mod_cast r.fl
  have fu : (T:ℝ)*k < 256*((n:ℝ)+1)^2 := by exact_mod_cast r.fu
  have eq : ⌊p*T⌋₊ = n := Nat.floor_eq_iff (by positivity) |>.mpr
    ⟨le_of_sq_le_sq (by linarith) (by positivity),lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)⟩
  rw [eq]
  refine ⟨?_,?_,q.forbidden⟩
  · intro i hi
    have h : 9*((T:ℝ)*k)*(T^2:ℝ)^2 ≤ 4096*(hits (tables T i) (cols T):ℝ)^2 := by
      exact_mod_cast q.square i hi
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = 9*(p*T)^2*(T^2:ℝ)^2/16 := by unfold p; ring
      _ ≤ _ := by rw [sq]; linarith
  · intro s l nd sub
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast q.tail s l nd sub
end C12.Matrix
