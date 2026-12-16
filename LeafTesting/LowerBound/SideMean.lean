import LeafTesting.Marginal.Dual

namespace C12.Dual
open C12.Matrix MeasureTheory
open scoped Classical

theorem side_mean (T : Nat) (F : Finset X) (g : Bool → ℝ) (hg : ∀ u, 0 < g u)
    (ν : Measure X) [IsProbabilityMeasure ν] :
    let P := Measure.pi (fun _ : Fin T => ν)
    let f := fun s : Fin T → X => rs (List.range T)
      (fun j => 2*g (decide (Elim.extendInput s j ∉ F)) + 1/(T:ℝ))
    Integrable f P ∧ (∫ s, f s ∂P) ≤
      T*(2*g false + 1/(T:ℝ) + 2*g true*ν.real ((F:Set X)ᶜ)) := by
  intro P f
  let b := 2*g false + 1/(T:ℝ)
  let C := b + 2*g true*ν.real ((F:Set X)ᶜ)
  let z := fun j (s : Fin T → X) ↦ 2*g (decide (Elim.extendInput s j ∉ F)) + 1/(T:ℝ)
  have each (j : Nat) (hj : j < T) :
      Integrable (z j) P ∧ (∫ s, z j s ∂P) ≤ C := by
    let A : Set (Fin T → X) :=
      (({⟨j,hj⟩} : Finset (Fin T)) : Set (Fin T)).pi (fun _ ↦ (F : Set X)ᶜ)
    have hm : MeasurableSet A := (Set.to_countable A).measurableSet
    have prob : P.real A = ν.real ((F : Set X)ᶜ) := by
      simp only [Measure.real,P,A,Measure.pi_pi_finset,Finset.prod_singleton]
    let d := 2*g true - 2*g false
    let I := A.indicator (fun _ ↦ (1:ℝ))
    have eq : z j = fun s ↦ b + d * I s := by
      funext s
      have mem : s ∈ A ↔ s ⟨j,hj⟩ ∉ F := by simp [A]
      by_cases h : s ⟨j,hj⟩ ∈ F <;>
        simp [I,z,Elim.extendInput,hj,b,d,mem,h]
      ring
    rw [eq]
    have im : Measurable I := measurable_const.indicator hm
    have hi : Integrable I P := by
      apply (integrable_const (μ := P) (1:ℝ)).mono' im.aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun s ↦ by by_cases h : s ∈ A <;> simp [I,h])
    have mi : (∫ s, I s ∂P) = P.real A := by
      have hp (s) : 0 ≤ I s := by by_cases h : s ∈ A <;> simp [I,h]
      have e : (fun s ↦ ENNReal.ofReal (I s)) = A.indicator (fun _ ↦ (1:ENNReal)) := by
        funext s
        by_cases h : s ∈ A <;> simp [I,h]
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp)
        im.aestronglyMeasurable,e,lintegral_indicator hm,lintegral_const]
      simp [Measure.real]
    refine ⟨(integrable_const b).add (hi.const_mul d),?_⟩
    rw [integral_add (integrable_const b) (hi.const_mul d), integral_const,probReal_univ,one_smul,
      integral_const_mul,mi,prob]
    unfold C d
    have nonneg : 0 ≤ ν.real ((F : Set X)ᶜ) := ENNReal.toReal_nonneg
    linarith only [mul_nonneg (hg false).le nonneg]
  let h := fun l (s : Fin T → X) ↦ rs l (fun j ↦ z j s)
  have aux (l : List Nat) (hl : ∀ j ∈ l, j < T) :
      Integrable (h l) P ∧ (∫ s, h l s ∂P) ≤ l.length*C := by
    induction l with
    | nil => simp [h,rs]
    | cons j l ih =>
      obtain ⟨u,v⟩ := each j (hl _ (by simp))
      obtain ⟨a,bh⟩ := ih (fun k hk ↦ hl _ (List.mem_cons_of_mem _ hk))
      have step : h (j::l) = fun s ↦ z j s + h l s := by funext s; simp [h,rs]
      rw [step]
      refine ⟨u.add a,?_⟩
      rw [integral_add u a,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [v,bh]
  have r := aux (List.range T) (fun _ hj ↦ List.mem_range.mp hj)
  rw [List.length_range] at r
  exact r

end C12.Dual
