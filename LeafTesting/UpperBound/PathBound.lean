import LeafTesting.UpperBound.PathEnergy
import LeafTesting.UpperBound.PathAverage
import LeafTesting.UpperBound.PathLoss
import LeafTesting.UpperBound.MaskSum
namespace C12.Experts
variable {I : Type}
theorem recovered (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1) (i : I)
    (l : List (Round I)) (w : I → ℝ) (hw : Good w) :
    expect γ l w (total l) - errors i l ≤ potential w i / γ + 2*γ*l.length := by
  have e := expect_total γ l w 0
  simp only [zero_add] at e
  rw [e]
  have q := path_loss γ hg hu i l w hw
  have a := path_average γ hg hu i l w hw
  have b := mul_le_mul_of_nonneg_left (path_energy γ hg hu i l w hw) hg.le
  linarith only [q,a,b]

theorem recovered_finite [Fintype I] [Nonempty I] (l : List (Round I)) (i : I)
    (ht : 0 < l.length) (hn : 2 ≤ Fintype.card I) (hu : Fintype.card I ≤ 2^l.length) :
    let γ := Real.sqrt (Real.log (Fintype.card I) / (2*l.length))
    expect γ l (fun _ => 1/(Fintype.card I:ℝ)) (total l) - errors i l ≤
      Real.sqrt (8*l.length*Real.log (Fintype.card I)) := by
  intro γ
  obtain ⟨a,b,c⟩ := exact_tune _ _ ht hn hu
  obtain ⟨hp,s⟩ := uniform_prior I
  have u := recovered γ a b i l _ hp
  unfold potential at u
  rw [s,Real.log_one] at u
  rw [← c]
  simpa only [one_div,Real.log_inv,sub_neg_eq_add,zero_add,γ] using u

theorem recovered_prior (p : I → ℝ) (hp : Good p) (s : (∑' i, p i) = 1)
    (l : List (Round I)) (ht : 0 < l.length) (i : I) :
    expect (1/Real.sqrt l.length) l p (total l) - errors i l ≤
      (2+Real.log (1/p i))*Real.sqrt l.length := by
  obtain ⟨a,b,c⟩ := countable_tune _ ht _ (hp.1 i)
  have u := recovered _ a b i l p hp
  unfold potential at u
  rw [s,Real.log_one] at u
  exact u.trans_eq c
end C12.Experts
