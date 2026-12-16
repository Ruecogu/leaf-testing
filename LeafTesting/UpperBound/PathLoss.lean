import LeafTesting.UpperBound.PathEstimate
import LeafTesting.UpperBound.SignedSum
namespace C12.Experts
open Upper
variable {I : Type}

private theorem expect_shift (γ : ℝ) (l : List (Round I)) (w : I → ℝ)
    (c : ℝ) (f : List Bool → ℝ) :
    expect γ l w (fun t ↦ c + f t) = c + expect γ l w f := by
  induction l generalizing w f with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨b,y⟩ := z
    simp only [expect,ih]
    ring

private theorem signed_loss (γ r u : ℝ) (hr : 0 < r) (wr : u ≤ r) (sl : r-u ≤ γ)
    (b y : Bool) :
    r*mistake true y + (1-r)*mistake false y - mistake b y ≤
      r*((digit b-u)*hat r y true) + (1-r)*((digit b-u)*hat r y false) + γ := by
  have e := (signed_moments r u hr wr y).1
  have d : r*mistake true y + (1-r)*mistake false y - mistake b y =
      (digit b-r)*sign y := by
    cases b <;> cases y <;> simp [mistake,digit,sign] <;> ring
  have c : (u-r)*sign y ≤ γ := by
    cases y <;> norm_num [sign,digit] <;> linarith
  rw [d]
  linarith only [c,congrArg (fun t ↦ (digit b-u)*t) e]

theorem path_loss (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1) (i : I)
    (l : List (Round I)) (w : I → ℝ) (hw : Good w) :
    loss γ l w - errors i l ≤
      expect γ l w (fun t => accum γ i (fun b u g => (b-u)*g) l t w) + γ*l.length := by
  induction l generalizing w with
  | nil => simp [loss,errors,expect,accum]
  | cons z l ih =>
    obtain ⟨b,y⟩ := z
    obtain ⟨gr,wr,ru,sl⟩ := valid γ hg hu w hw i b
    have hr := hg.trans_le gr
    have step := signed_loss γ _ _ hr wr sl (b i) y
    have hw' := (weights w hw i b (γ*sign y/rate γ w b)).2.2.2.1
    have yes := mul_le_mul_of_nonneg_left (ih _ hw') hr.le
    have no := mul_le_mul_of_nonneg_left (ih w hw) (sub_nonneg.mpr ru)
    have e : errors i ((b,y)::l) = mistake (b i) y + errors i l := by simp [errors]
    rw [loss,e,expect,List.length_cons,Nat.cast_add,Nat.cast_one]
    simp only [accum,probe_step,skip_step,expect_shift]
    linarith only [step,yes,no]

end C12.Experts
