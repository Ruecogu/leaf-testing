import LeafTesting.UpperBound.Potential
import LeafTesting.UpperBound.SignedStep

namespace C12.Upper

private theorem combine (r a c p d m γ ε : ℝ) (hg : 0 < γ)
    (h : γ*(r*a+(1-r)*c-m)+r*d ≤ γ*ε) :
    r*(a+(p+d)/γ)+(1-r)*(c+p/γ) ≤ m+p/γ+ε := by
  field_simp
  linarith

theorem drift (M : List Mask) (i : Mask) (hi : i ∈ M) (w : Wts) (hw : ∀ j, 0 < w j)
    (b : Tips) (y : Bool) (γ r δ : ℝ) (hg : 0 < γ) (wr : share M w b ≤ r)
    (gr : γ ≤ r) (ru : r ≤ 1) (slack : r-share M w b ≤ γ+δ) :
    r*(mistake true y + pot M i (update w b (γ*sign y/r))/γ) +
      (1-r)*(mistake false y + pot M i w/γ) ≤ mistake (b i) y + pot M i w/γ + (2*γ+δ) := by
  have sy : |sign y| ≤ 1 := by
    cases y <;> norm_num [sign, digit]
  have loss : r*mistake true y + (1-r)*mistake false y - mistake (b i) y =
      (digit (b i)-r)*sign y := by
    cases y <;> cases b i <;> simp [mistake, digit, sign] <;> ring
  rw [pot_step M i hi w hw b]
  apply combine _ _ _ _ _ _ _ _ hg
  rw [loss]
  exact signed_step γ _ r _ _ δ hg (share_bounds M i hi w hw b).1 wr gr ru slack sy

end C12.Upper
