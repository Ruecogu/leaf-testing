import LeafTesting.Probability.WordLaw
import LeafTesting.Construction.SubsetProb
namespace C12.Original
open MeasureTheory
open scoped Classical
noncomputable section
variable (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) (T : ℕ)

theorem fixed_mean (s : Finset (Fin T)) :
    (iid (coin p lo hi) T).avg (fun x => ((s.filter fun i => x i = true).card : ℝ)) =
      s.card * p := by
  let P := coin p lo hi
  have one (i : Fin T) : (iid P T).Pr (fun x => x i = true) = p := by
    have h := all_on P T {i} (fun b => b = true)
    simpa [Law.Pr,Law.avg,P,coin] using h
  calc
    _ = ∑ i ∈ s, (iid P T).Pr (fun x => x i = true) := by
      unfold Law.Pr Law.avg
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum]
      dsimp only
      refine congrArg ((iid P T).w x * ·) ?_
      calc
        _ = ∑ _i ∈ s.filter (fun i => x i = true), (1:ℝ) := by simp
        _ = _ := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : x i = true <;> simp [h]
    _ = _ := by simp [one]

def cnt {T : ℕ} (x : Fin T → Bool) := (Finset.univ.filter fun i => x i = true).card

theorem binomial_mass (j : ℕ) :
    (iid (coin p lo hi) T).Pr (fun x => cnt x = j) =
      (T.choose j:ℝ)*p^j*(1-p)^(T-j) := by
  let U := (Finset.univ : Finset (Fin T))
  let S := fun x : Fin T → Bool => U.filter fun i => x i = true
  have size : (Finset.univ.filter (fun x : Fin T → Bool => cnt x = j)).card =
      T.choose j := by
    rw [← show (U.powersetCard j).card = T.choose j by simp [U]]
    apply Finset.card_bij (fun x _ => S x)
    · intro x hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ eq
      funext i
      have h := Finset.ext_iff.mp eq i
      simpa [S,U] using h
    · intro t ht
      refine ⟨fun i => decide (i ∈ t),?_,?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        have ee : (U.filter fun i => decide (i ∈ t) = true) = t := by ext i; simp [U]
        exact (congrArg Finset.card ee).trans (Finset.mem_powersetCard.mp ht).2
      · ext i
        simp [S,U]
  unfold Law.Pr Law.avg
  simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  calc
    _ = ∑ _x ∈ Finset.univ.filter (fun x : Fin T → Bool => cnt x = j),
        p^j*(1-p)^(T-j) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have eq : (S x).card = j := (Finset.mem_filter.mp hx).2
      change (∏ i ∈ U, if x i then p else 1-p) = _
      rw [← Finset.prod_filter_mul_prod_filter_not U (fun i => x i = true)]
      have e : (U.filter fun i => x i ≠ true).card = T-j := by
        have z := Finset.card_filter_add_card_filter_not (s := U) (fun i => x i = true)
        change (S x).card + _ = _ at z
        rw [eq,show U.card = T by simp [U]] at z
        rw [Nat.add_comm] at z
        exact (Nat.sub_eq_of_eq_add z.symm).symm
      congr 1
      · rw [← eq,← Finset.prod_const]
        exact Finset.prod_congr rfl (fun i h => ite_eq_left (Finset.mem_filter.mp h).2)
      · rw [← e,← Finset.prod_const]
        exact Finset.prod_congr rfl (fun i h => ite_eq_right (Finset.mem_filter.mp h).2)
    _ = _ := by rw [Finset.sum_const,size,nsmul_eq_mul,mul_assoc]

include lo hi in
theorem row_binomial {X : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (ν : Measure X) [IsProbabilityMeasure ν] (b : X → Bool)
    (he : ν.real {x | b x = true} = p) (j : ℕ) :
    (Measure.pi (fun _ : Fin T => ν)).real {x | cnt (fun i => b (x i)) = j} =
      (T.choose j:ℝ)*p^j*(1-p)^(T-j) :=
  (word_law ν T b p lo hi he (fun w => cnt w = j)).trans (binomial_mass p lo hi T j)
end
end C12.Original
