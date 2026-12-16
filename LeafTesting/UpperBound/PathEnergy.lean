import LeafTesting.UpperBound.PathEstimate
import LeafTesting.UpperBound.SignedSum
namespace C12.Experts
open Upper
variable {I : Type}

private theorem expect_add_const (γ : ℝ) (l : List (Round I)) (w : I → ℝ)
    (c : ℝ) (f : List Bool → ℝ) :
    expect γ l w (fun t ↦ c + f t) = c + expect γ l w f := by
  induction l generalizing w f with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨b,y⟩ := z
    simp only [expect,ih]
    ring

theorem path_energy (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1) (i : I)
    (l : List (Round I)) (w : I → ℝ) (hw : Good w) :
    expect γ l w (fun t => accum γ i (fun _ u g => u*g^2) l t w) ≤ l.length := by
  induction l generalizing w with
  | nil => simp [expect,accum]
  | cons z l ih =>
    obtain ⟨b,y⟩ := z
    obtain ⟨gr,fr,ru,_⟩ := valid γ hg hu w hw i b
    have rp := hg.trans_le gr
    obtain ⟨_,_,eq,le⟩ := signed_moments _ _ rp fr y
    have up := (weights w hw i b (γ*sign y/rate γ w b)).2.2.2.1
    have yes := mul_le_mul_of_nonneg_left (ih _ up) rp.le
    have no := mul_le_mul_of_nonneg_left (ih w hw) (sub_nonneg.mpr ru)
    simp only [expect,accum,skip_step,probe_step,expect_add_const,List.length_cons,Nat.cast_succ]
    linarith only [yes,no,eq,le]

end C12.Experts
