import LeafTesting.Protocol.PublicPlay
import LeafTesting.Probability.RealIID
import LeafTesting.Probability.InputMeasure
import LeafTesting.Probability.Conditional

open MeasureTheory
noncomputable section
namespace C12.Matrix
open Sampling Adaptive Protocol
variable {Ω : Type} [MeasurableSpace Ω]

theorem joint_cylinder {T : Nat} (ht : start ≤ T) (h : H) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Nat → X × Bool → Bool) (E : Set Ω) (he : MeasurableSet E) :
    (mix (scenarios T) μ).real {z | (∀ j < T, B j (initial ht h z.sample j) = true) ∧ z.coin ∈ E}
    = ((List.range T).map (fun j ↦ oneP T ht h (B j))).prod * μ.real E := by
  have e := mix_rect (scenarios T) (valid_length T ht) μ (cylinder ht h B) E he
  rw [scen_event, iid_probability] at e
  simpa only [cylinder, List.all_eq_true,List.mem_range,initial] using e

theorem coord_prob {T : Nat} (ht : start ≤ T) (h : H) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (i : Nat) (hi : i < T) (B : X × Bool → Bool) :
    (mix (scenarios T) μ).real {z | B (initial ht h z.sample i) = true} = oneP T ht h B := by
  let b := fun j : Nat ↦ if j = i then B else (fun _ ↦ true)
  have e := joint_cylinder ht h μ b Set.univ MeasurableSet.univ
  have ev (s : Scenario) : (∀ j < T, b j (initial ht h s j) = true) ↔
      B (initial ht h s i) = true := by
    constructor
    · intro a; simpa [b] using a i hi
    · intro a j _
      by_cases hji : j = i
      · simpa [b,hji] using a
      simp [b,hji]
  have mul (js : List Nat) (nd : js.Nodup) :
      (js.map (fun j ↦ oneP T ht h (b j))).prod =
        if i ∈ js then oneP T ht h B else 1 := by
    induction js with
    | nil => simp
    | cons j js ih =>
      obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.prod_cons,ih nd']
      by_cases eq : j = i
      · subst j; simp [b,out]
      simp [b,eq,Ne.symm eq,oneP_univ]
  rw [mul _ List.nodup_range] at e
  simpa only [ev,Set.mem_univ,and_true,probReal_univ,mul_one,List.mem_range,hi,↓reduceIte] using e

theorem independent_events {T : Nat} (ht : start ≤ T) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Scenario → Bool) (E : Set Ω) (he : MeasurableSet E) :
    (mix (scenarios T) μ).real {z | B z.sample = true ∧ z.coin ∈ E} =
    (mix (scenarios T) μ).real {z | B z.sample = true} * μ.real E := by
  have a := mix_rect _ (valid_length T ht) μ B Set.univ MeasurableSet.univ
  simp only [Set.mem_univ,and_true,probReal_univ,mul_one] at a
  rw [a, mix_rect _ (valid_length T ht) μ B E he]


theorem coord_input {T : Nat} (ht : start ≤ T) (h : H) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (i : Nat) (hi : i < T) (B : X → Bool) :
    (mix (scenarios T) μ).real {z | B (initial ht h z.sample i).1 = true} =
      (muT T ht).real {x | B x = true} := by
  rw [coord_prob ht h μ i hi (fun z ↦ B z.1), marginal,mu_apply]

theorem coord_label {T : Nat} (ht : start ≤ T) (h : H) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (i : Nat) (hi : i < T) (x : X)
    (pos : 0 < (muT T ht).real {x}) :
    (mix (scenarios T) μ).real {z | (initial ht h z.sample i).1 = x ∧
      (initial ht h z.sample i).2 = true} / (muT T ht).real {x} =
        1/4 + 3/4*(if predict h x then (1:ℝ) else 0) := by
  have inp : (muT T ht).real {x} = inputP T ht (singleton x) := by
    rw [← mu_apply]; simp [singleton]
  rw [inp] at pos ⊢
  have a := coord_prob ht h μ i hi (fun z ↦ singleton x z.1 && z.2)
  rw [← conditional T ht h x pos,← a]
  simp [singleton]

end C12.Matrix
