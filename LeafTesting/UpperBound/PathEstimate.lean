import LeafTesting.Construction.OriginalRate
namespace C12.Experts
open Upper
noncomputable section
variable {I : Type}
def accum (γ : ℝ) (i : I) (pay : ℝ → ℝ → ℝ → ℝ) :
    List (Round I) → List Bool → (I → ℝ) → ℝ
  | (b,y)::l,a::t,w =>
    let g := hat (rate γ w b) y a
    pay (digit (b i)) (fraction w b) g + accum γ i pay l t (nextW w b (γ*g))
  | _,_,_ => 0

private theorem path_step (γ u b g : ℝ) (hg : 0 < γ) (lo : 0 ≤ u) (hi : u ≤ 1)
    (hs : |γ*g| ≤ 1) :
    (b-u)*g + (Real.log (1+u*(Real.exp (γ*g)-1)) - b*(γ*g))/γ ≤ γ*(u*g^2) := by
  have arg : 0 < 1+u*(Real.exp (γ*g)-1) := by
    rcases lo.eq_or_lt with e | e
    · simp [← e]
    · linarith [mul_pos e (Real.exp_pos (γ*g))]
  have e : Real.exp (γ*g)-1 ≤ γ*g+(γ*g)^2 := by
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hs)).2]
  rw [← le_sub_iff_add_le',div_le_iff₀ hg]
  linarith only [Real.log_le_sub_one_of_pos arg,mul_le_mul_of_nonneg_left e lo]

theorem signed_path (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1) (i : I)
    (l : List (Round I)) (t : List Bool) (w : I → ℝ) (hw : Good w) :
    accum γ i (fun b u g => (b-u)*g) l t w ≤ potential w i/γ +
      γ*accum γ i (fun _ u g => u*g^2) l t w := by
  induction l generalizing t w with
  | nil =>
    simpa [accum] using div_nonneg (weights w hw i (fun _ => false) 0).1 hg.le
  | cons z l ih =>
    obtain ⟨b,y⟩ := z
    cases t with
    | nil => simpa [accum] using div_nonneg (weights w hw i b 0).1 hg.le
    | cons a t =>
      let g := hat (rate γ w b) y a
      have gr := (valid γ hg hu w hw i b).1
      have hs : |γ*g| ≤ 1 := by
        have r := hg.trans_le gr
        have h := (div_le_one r).mpr gr
        cases a <;> cases y <;> norm_num [g,hat,sign,digit,abs_mul,abs_div,abs_of_pos hg,abs_of_pos r,
          ← div_eq_mul_inv,h]
      obtain ⟨_,lo,hi,good,eq⟩ := weights w hw i b (γ*g)
      have u := ih t _ good
      rw [eq,add_div] at u
      have v := path_step γ _ (digit (b i)) g hg lo hi hs
      simp only [accum]
      unfold g at u v
      linarith only [u,v]
theorem uniform_path [Fintype I] [Nonempty I] (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1) (i : I)
    (l : List (Round I)) (t : List Bool) :
    let w := fun _ : I => 1/(Fintype.card I:ℝ)
    accum γ i (fun b u g => (b-u)*g) l t w ≤ Real.log (Fintype.card I)/γ +
      γ*accum γ i (fun _ u g => u*g^2) l t w := by
  obtain ⟨hw,sw⟩ := uniform_prior I
  have e := signed_path γ hg hu i l t _ hw
  unfold potential at e
  rw [sw,Real.log_one] at e
  simpa only [one_div,Real.log_inv,sub_neg_eq_add,zero_add] using e
end
end C12.Experts
