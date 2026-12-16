import LeafTesting.UpperBound.ExpertBound
namespace C12.Experts
open Upper Dim

theorem original_rate (T d : Nat) (hd : 1 ≤ d) (hdt : d ≤ T) (hl : 8 ≤ Real.log T) :
    Real.sqrt (8*T*Real.log (masks T d).length) ≤ 3*Real.sqrt (d*T*Real.log T) := by
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0:ℝ) < d := by linarith
  have tp : (0:ℝ) < T := by exact_mod_cast hd.trans hdt
  have mp : (0:ℝ) < (masks T d).length := by exact_mod_cast masks_pos T d
  have h := Real.log_le_log mp (sharp_count T d hd hdt)
  rw [Real.log_pow,Real.log_div (by positivity) dp.ne',
    Real.log_mul (Real.exp_pos _).ne' tp.ne',Real.log_exp] at h
  have u : 8*(1+Real.log T-Real.log d) ≤ 9*Real.log T := by
    linarith only [hl,Real.log_nonneg d1]
  have lp : 0 ≤ Real.log T := by linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h tp.le,
    mul_le_mul_of_nonneg_left u (mul_nonneg dp.le tp.le)]

noncomputable def hat (r : ℝ) (y probe : Bool) : ℝ := if probe then sign y/r else 0

theorem signed_moments (r w : ℝ) (hr : 0 < r) (hw : w ≤ r) (y : Bool) :
    r*hat r y true + (1-r)*hat r y false = sign y ∧
    r*(hat r y true)^2 + (1-r)*(hat r y false)^2 = 1/r ∧
    w*(r*(hat r y true)^2 + (1-r)*(hat r y false)^2) = w/r ∧ w/r ≤ 1 := by
  have h : r*(hat r y true)^2 + (1-r)*(hat r y false)^2 = 1/r := by
    cases y <;> norm_num [hat,sign,digit] <;> field_simp
  refine ⟨?_,h,by rw [h]; ring,(div_le_one hr).mpr hw⟩
  simp [hat]
  field_simp

theorem update_interval (γ r : ℝ) (hg : 0 < γ) (hr : γ ≤ r) (b y probe : Bool) :
    Real.exp (-1) ≤ Real.exp (γ*digit b*hat r y probe) ∧
      Real.exp (γ*digit b*hat r y probe) ≤ Real.exp 1 := by
  have hp := hg.trans_le hr
  have gd := (div_le_one hp).mpr hr
  have gn := div_nonneg hg.le hp.le
  rw [Real.exp_le_exp, Real.exp_le_exp]
  cases b <;> cases y <;> cases probe <;>
    norm_num [hat,digit,sign,div_eq_mul_inv] at gd gn ⊢ <;> constructor <;> linarith

variable {I : Type}

theorem kernel_moments (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1) (w : I → ℝ) (hw : Good w)
    (i : I) (b : I → Bool) (y : Bool) (l : List (Round I)) :
    let r := rate γ w b
    let z := fun t : List Bool ↦ hat r y (t.headD false)
    expect γ ((b,y)::l) w z = sign y ∧
    fraction w b * expect γ ((b,y)::l) w (fun t ↦ (z t)^2) = fraction w b / r ∧
    fraction w b / r ≤ 1 := by
  obtain ⟨gr,wr,_⟩ := valid γ hg hu w hw i b
  obtain ⟨a,_,c,d⟩ := signed_moments _ _ (hg.trans_le gr) wr y
  simp only [expect,List.headD_cons,expect_const]
  exact ⟨a,c,d⟩

theorem follow_one (l : List (Round Unit)) :
    total l (l.map (fun z ↦ z.1 ())) - errors () l = 0 := by
  apply sub_eq_zero.mpr
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨b,y⟩ := z
    simp [total,errors] at ih ⊢
    exact ih

end C12.Experts
