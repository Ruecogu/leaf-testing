import LeafTesting.Marginal.DualCover
import LeafTesting.UpperBound.SharpCount

namespace C12.Panels
open C12.Matrix Dim Upper

private theorem mask_limits (t d : ℕ) (ht : 0 < t) (dp : 1 ≤ d) :
    let N := (masks t (min d t)).length
    2 ≤ N ∧ N ≤ 2^t ∧ Real.log N ≤ d * Real.log (Real.exp 1*t) := by
  let k := min d t
  have hk : 1 ≤ k := le_min dp ht
  have two : 2 ≤ (masks t k).length := by
    have aux (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ (masks a b).length := by
      cases a with
      | zero => omega
      | succ a =>
        cases b with
        | zero => omega
        | succ b => exact masks_two a b
    exact aux t k ht hk
  refine ⟨two, count_binary t k, ?_⟩
  have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have kd : (k:ℝ) ≤ d := by exact_mod_cast min_le_left d t
  have mp : (0:ℝ) < (masks t k).length := by exact_mod_cast masks_pos t k
  have e : 1 ≤ Real.exp 1*t :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by norm_num)) tp
  have q := Real.log_le_log mp (sharp_count t k hk (min_le_right d t))
  rw [Real.log_pow] at q
  have u : Real.log (Real.exp 1*t/k) ≤ Real.log (Real.exp 1*t) :=
    Real.log_le_log (by positivity) (div_le_self (by positivity) kp)
  exact q.trans ((mul_le_mul_of_nonneg_left u (Nat.cast_nonneg k)).trans
    (mul_le_mul_of_nonneg_right kd (Real.log_nonneg e)))

theorem tail_panel (xs : List X) (d : ℕ) (hd : Dim.HasDim predict (fun _ => True) d)
    (dp : 1 ≤ d) (ht : 0 < xs.length) :
    ∃ (N : ℕ) (b : Fin N → ℕ → Bool), 2 ≤ N ∧ N ≤ 2^xs.length ∧
      Real.log N ≤ d * Real.log (Real.exp 1*xs.length) ∧
      ∀ h : H, ∃ i, ∀ j : ℕ, (hj : j < xs.length) → b i j = predict h xs[j] := by
  by_cases short : xs.length < d
  · let m := xs.length
    have mp : 1 ≤ m := ht
    have c : Fintype.card (Fin m → Bool) = 2^m := by simp
    let e := Fintype.equivFinOfCardEq c
    let b := fun (i : Fin (2^m)) (j : ℕ) => if hj : j < m then e.symm i ⟨j,hj⟩ else false
    refine ⟨2^m,b,?_,le_rfl,?_,?_⟩
    · simpa using Nat.pow_le_pow_right (by decide : 0 < 2) mp
    · have one : (1:ℝ) ≤ m := by exact_mod_cast mp
      have md : (m:ℝ) ≤ d := by exact_mod_cast short.le
      have logtwo : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,
        Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp]
      exact mul_le_mul md (by linarith [Real.log_nonneg one] : Real.log 2 ≤ 1 + Real.log m)
        (Real.log_nonneg (by norm_num)) (by positivity)
    · intro h
      refine ⟨e (fun j => predict h xs[j.val]),?_⟩
      intro j hj
      simp [b,show j < m from hj]
  let M := masks xs.length (min d xs.length)
  let b := fun (i : Fin M.length) (j : ℕ) ↦
    (expert predict (fun _ ↦ True) (M.get i) xs)[j]?.getD false
  obtain ⟨two,binary,logs⟩ := mask_limits xs.length d ht dp
  refine ⟨M.length,b,two,binary,logs,?_⟩
  intro h
  have bound : ¬ Shat predict (d+1) (fun _ ↦ True) := fun e ↦
    Nat.not_succ_le_self _ (hd.2 _ e)
  obtain ⟨m,l,c,e⟩ := expert_cover predict h xs bound True.intro
  have mem : m ∈ M := (mem_masks m _ _).mpr
    ⟨l, le_min c (List.count_le_length.trans l.le)⟩
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp mem
  refine ⟨i,?_⟩
  intro j hj
  unfold b
  rw [eq,e]
  simp [hj]

end C12.Panels
