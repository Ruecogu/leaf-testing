import LeafTesting.LowerBound.RealRate
namespace C12.Marginal
open Filter
noncomputable section

def scale (T : ℕ) := Real.sqrt ((T:ℝ)*Real.log T)
def block (N : ℕ) := Real.sqrt ((N:ℝ)*(⌈Real.logb 4 (N:ℝ)⌉₊:ℝ))

private theorem compare (N j : ℕ) (hn : 2 ≤ N) (h : 2^j ≤ N) :
    scale (2^j*N) ≤ 3 * Real.sqrt ((2:ℝ)^j) * block N := by
  have np : (1:ℝ) < N := by exact_mod_cast hn
  have ap : (0:ℝ) < 2^j := by positivity
  have l := Real.log_le_log ap (by exact_mod_cast h : (2:ℝ)^j ≤ N)
  have lf := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have c := Nat.le_ceil (Real.logb 4 (N:ℝ))
  rw [Real.logb, div_le_iff₀ lf] at c
  have d := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4))
    (Nat.cast_nonneg (α := ℝ) ⌈Real.logb 4 (N:ℝ)⌉₊)
  have u : Real.log ((2:ℝ)^j*N) ≤ 9*(⌈Real.logb 4 (N:ℝ)⌉₊:ℝ) := by
    rw [Real.log_mul ap.ne' (by positivity)]
    unfold Real.logb at d ⊢
    linarith [Real.log_pos np]
  unfold scale block
  push_cast
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt ap.le, Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ (2:ℝ)^j*N by positivity)]

private def grow (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | j+1 => max (a (j+1)) (grow a j + 1)

theorem marginal_scale (start : ℕ) (r : ℕ → ℝ) (hr : ∀ T : ℕ, 0 < T → 0 < r T)
    (little : Tendsto (fun T ↦ r T / scale T) atTop (nhds 0)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ j, max (2^j) start ≤ N j) ∧
      StrictMono (fun j ↦ 2^j*N j) ∧
      (∀ j, r (2^j*N j) / scale (2^j*N j) ≤ ((2:ℝ)^j)⁻¹) ∧
      ∀ V : ℕ → ℝ, (∀ j ≥ 1, 127/16384 * block (N j) ≤ V (2^j*N j)) →
        Tendsto (fun j ↦ V (2^j*N j) / r (2^j*N j)) atTop atTop := by
  have ex (j : ℕ) : ∃ a, ∀ T ≥ a, r T / scale T ≤ ((2:ℝ)^j)⁻¹ := by
    exact eventually_atTop.mp ((little.eventually (gt_mem_nhds (by positivity :
      (0:ℝ) < ((2:ℝ)^j)⁻¹))).mono fun _ h ↦ le_of_lt h)
  let a := fun j ↦ max (max (2^j) start) (max 2 (ex j).choose)
  let N := grow a
  have high (j) : a j ≤ N j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_left _ _
  have mono : StrictMono N := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_succ_le (le_max_right _ _)
  have low (j) := (max_le_iff.mp (high j)).1
  have hn (j) := max_le_iff.mp (max_le_iff.mp (high j)).2
  have sm (j : ℕ) : N j ≤ 2^j*N j := Nat.le_mul_of_pos_left _ (by positivity)
  have st (j : ℕ) : r (2^j*N j) / scale (2^j*N j) ≤ ((2:ℝ)^j)⁻¹ :=
    (ex j).choose_spec _ ((hn j).2.trans (sm j))
  refine ⟨N,mono,low,?_,st,?_⟩
  · intro i j hij
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (mono hij) (by positivity : 0 < 2^i))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hij.le))
  intro V hv
  have lim := (Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2))).const_mul_atTop (by norm_num : (0:ℝ) < 127/49152)
  refine tendsto_atTop_mono' atTop ?_ lim
  exact eventually_atTop.mpr ⟨1, fun j hj ↦ by
    have tp : 1 < 2^j*N j := (hn j).1.trans (sm j)
    have sp : 0 < scale (2^j*N j) := by
      have l := Real.log_pos (by exact_mod_cast tp : (1:ℝ) < ↑(2^j*N j : ℕ))
      exact Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast (Nat.zero_lt_of_lt tp)) l)
    have p : (0:ℝ) < 2^j := by positivity
    have q : r (2^j*N j) * (2:ℝ)^j ≤ scale (2^j*N j) := by
      have s := (div_le_iff₀ sp).mp (st j)
      rw [inv_mul_eq_div] at s
      exact (le_div_iff₀ p).mp s
    have sq := compare (N j) j (hn j).1 (max_le_iff.mp (low j)).1
    have step : r (2^j*N j) * Real.sqrt ((2:ℝ)^j) ≤ 3 * block (N j) := by
      apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr p)
      rw [mul_assoc, ← pow_two, Real.sq_sqrt p.le]
      linarith only [q,sq]
    apply (le_div_iff₀ (hr _ (Nat.zero_lt_of_lt tp))).mpr
    change 127/49152 * Real.sqrt ((2:ℝ)^j) * _ ≤ _
    linarith only [step,hv j hj]⟩

end
end C12.Marginal
