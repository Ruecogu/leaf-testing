import LeafTesting.Probability.PairCollision
import LeafTesting.Marginal.BlockAtom

namespace C12.Marginal
open MeasureTheory C12.Matrix Sampling

theorem uniform_support (T : ℕ) (ht : start ≤ T) :
    muT T ht {x : X | x.val.1 = T} = 1 := by
  have pos : 0 < T := lt_of_lt_of_le (by decide : 0 < start) ht
  have := mu_prob T ht
  have h := mu_apply T ht (fun x ↦ decide (x.val.1 = T))
  have e (j : Nat) : (point ht j).val.1 = T := by unfold point; split <;> rfl
  simp only [decide_eq_true_eq,inputP,e,↓reduceIte,total_const,Nat.mul_one,cols,indices_length,
    Nat.cast_pow,div_self (by positivity : (T:ℝ)^3 ≠ 0)] at h
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_one]
  exact h

theorem uniform_collision (T : ℕ) (ht : start ≤ T) :
    (Measure.pi (fun _ : Fin T => muT T ht)).real {s | ¬ Function.Injective s} ≤
      (T.choose 2 : ℝ)/(T:ℝ)^3 ∧ (T.choose 2 : ℝ)/(T:ℝ)^3 ≤ 1/(2*(T:ℝ)) := by
  have := mu_prob T ht
  let P := Measure.pi (fun _ : Fin T => muT T ht)
  let A := (Set.univ : Set (Fin T)).pi (fun _ ↦ {x : X | x.val.1 = T})
  have ha : P A = 1 := by
    unfold P A
    rw [Measure.pi_pi]
    simp [uniform_support]
  have hm : MeasurableSet A := (Set.to_countable A).measurableSet
  have hn : P.real Aᶜ = 0 := by
    rw [Measure.real,measure_compl hm (measure_ne_top P _),ha,measure_univ,tsub_self,
      ENNReal.toReal_zero]
  have sub : {s : Fin T → X | ¬ Function.Injective s} ⊆ collision T T ∪ Aᶜ := by
    intro s hs
    by_cases h : s ∈ A
    · left
      unfold Function.Injective at hs
      push Not at hs
      obtain ⟨a,b,e,d⟩ := hs
      exact ⟨a,b,d,h a (Set.mem_univ _),e⟩
    · exact Or.inr h
  have b := collision_sharp T T ht (muT T ht) 1 (mul_one _) (by
    intro x hx
    simpa using block_atom ht 1 le_rfl 0 (by simp) x hx)
  rw [one_pow,mul_one] at b
  refine ⟨(measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_),b.2⟩
  rw [hn,add_zero]
  exact b.1

end C12.Marginal
