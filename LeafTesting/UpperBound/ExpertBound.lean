import LeafTesting.UpperBound.Kernel
import LeafTesting.UpperBound.SummableWeights
import LeafTesting.UpperBound.PositivePrior
import LeafTesting.UpperBound.ExactTune
namespace C12.Experts
open Upper
variable {I : Type}
private theorem combine (r a c p d m γ ε : ℝ) (hg : 0 < γ)
    (h : γ*(r*a+(1-r)*c-m)+r*d ≤ γ*ε) :
    r*(a+(p+d)/γ)+(1-r)*(c+p/γ) ≤ m+p/γ+ε := by
  field_simp
  linarith

theorem valid (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1) (w : I → ℝ) (hw : Good w)
    (i : I) (b : I → Bool) : γ ≤ rate γ w b ∧ fraction w b ≤ rate γ w b ∧
    rate γ w b ≤ 1 ∧ rate γ w b - fraction w b ≤ γ := by
  obtain ⟨_,h,u,_⟩ := weights w hw i b 0
  unfold rate
  have p := mul_nonneg hg.le h
  have e := mul_nonneg hg.le (sub_nonneg.mpr u)
  have t := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr u)
  have q := mul_nonneg (sub_nonneg.mpr hu) h
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem bound (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1) (i : I)
    (l : List (Round I)) (w : I → ℝ) (hw : Good w) :
    loss γ l w ≤ errors i l + potential w i / γ + 2*γ*l.length := by
  induction l generalizing w with
  | nil =>
    simpa [loss,errors] using div_nonneg ((weights w hw i (fun _ => false) 0).1) hg.le
  | cons a l ih =>
    obtain ⟨b,y⟩ := a
    let r := rate γ w b
    let wp := nextW w b (γ*sign y/r)
    obtain ⟨gr,wr,ru,sl⟩ := valid γ hg hu w hw i b
    obtain ⟨_,f,_,hw',eq⟩ := weights w hw i b (γ*sign y/r)
    have sy : |sign y| ≤ 1 := by cases y <;> norm_num [sign,digit]
    have a := signed_step γ _ r (digit (b i)) (sign y) 0 hg f wr gr ru (by simpa using sl) sy
    have d : r*mistake true y + (1-r)*mistake false y - mistake (b i) y =
        (digit (b i)-r)*sign y := by
      cases y <;> cases b i <;> simp [mistake,digit,sign] <;> ring
    rw [← d] at a
    have drift : r*(mistake true y + potential wp i/γ) +
        (1-r)*(mistake false y + potential w i/γ) ≤ mistake (b i) y + potential w i/γ + 2*γ := by
      unfold wp
      rw [eq]
      exact combine _ _ _ _ _ _ _ _ hg (by simpa only [add_zero] using a)
    have yes := mul_le_mul_of_nonneg_left (ih wp hw') (show 0 ≤ r from hg.le.trans gr)
    have no := mul_le_mul_of_nonneg_left (ih w hw) (show 0 ≤ 1-r from sub_nonneg.mpr ru)
    rw [loss,List.length_cons,Nat.cast_add,Nat.cast_one]
    change r*(mistake true y + loss γ l wp) + (1-r)*(mistake false y + loss γ l w) ≤
      mistake (b i) y + errors i l + potential w i / γ + 2*γ*(l.length+1)
    linarith only [drift,yes,no]

theorem countable_experts (p : I → ℝ) (hp : Good p) (sum : (∑' i, p i) = 1)
    (l : List (Round I)) (i : I) :
    expect (1/Real.sqrt l.length) l p (total l) - errors i l ≤
      (2+Real.log (1/p i))*Real.sqrt l.length := by
  by_cases h : l.length = 0
  · simp [List.length_eq_zero_iff.mp h,expect,total,errors]
  obtain ⟨a,b,c⟩ := countable_tune _ (Nat.pos_of_ne_zero h) _ (hp.1 i)
  have u := bound _ a b i l p hp
  have e := expect_total (1/Real.sqrt l.length) l p 0
  simp only [zero_add] at e
  rw [e,← c]
  unfold potential at u
  rw [sum,Real.log_one] at u
  linarith only [u]

theorem finite_experts [Fintype I] [Nonempty I] (l : List (Round I)) (i : I)
    (ht : 0 < l.length) (hn : 2 ≤ Fintype.card I) (hu : Fintype.card I ≤ 2^l.length) :
    let γ := Real.sqrt (Real.log (Fintype.card I) / (2*l.length))
    expect γ l (fun _ => 1/(Fintype.card I:ℝ)) (total l) - errors i l ≤
      Real.sqrt (8*l.length*Real.log (Fintype.card I)) := by
  intro γ
  obtain ⟨a,b,c⟩ := exact_tune _ _ ht hn hu
  obtain ⟨hp,s⟩ := uniform_prior I
  have u := bound γ a b i l _ hp
  have e := expect_total γ l (fun _ => 1/(Fintype.card I:ℝ)) 0
  simp only [zero_add] at e
  rw [e,← c]
  unfold potential at u
  rw [s,Real.log_one] at u
  simp only [one_div,Real.log_inv,sub_neg_eq_add,zero_add] at u
  simp only [one_div]
  unfold γ at *
  linarith only [u]
end C12.Experts
