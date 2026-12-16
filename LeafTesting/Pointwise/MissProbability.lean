import LeafTesting.Pointwise.StarIntegrated
namespace C12.Star
open MeasureTheory Adaptive
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω]

def miss (T : Nat) (a : Run Ω) (i : Nat) : Set Ω := {w | probe T a i w = 0}

variable {T : Nat} {a : Run Ω} {P : Measure Ω} [IsProbabilityMeasure P] {u : Nat → ℝ}

private theorem mass_indicator {E : Set Ω} (hm : MeasurableSet E) :
    Integrable (E.indicator (fun _ ↦ (1:ℝ))) P ∧
    (∫ w, E.indicator (fun _ ↦ (1:ℝ)) w ∂P) = P.real E := by
  let f := E.indicator (fun _ ↦ (1:ℝ))
  have m : Measurable f := measurable_const.indicator hm
  have h (w) : 0 ≤ f w := by by_cases e : w ∈ E <;> simp [f,e]
  have e : (fun w ↦ ENNReal.ofReal (f w)) = E.indicator (fun _ ↦ (1:ENNReal)) := by
    funext w
    by_cases hw : w ∈ E <;> simp [f,hw]
  constructor
  · apply (integrable_const (μ := P) (1:ℝ)).mono' m.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun w ↦ by by_cases hw : w ∈ E <;> simp [f,hw])
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h)
      m.aestronglyMeasurable,e,lintegral_indicator hm,lintegral_const]
    simp [Measure.real]

theorem miss_bound (reg : Regular T P a u) (i : Nat) (ht : 0 < T) (hu : 0 < u i)
    (hp : Measurable (probe T a i)) (hc : Measurable (count T a i)) :
    P.real (miss T a i) ≤ 2*(∫ w, charge T a (mark a i) w ∂P)/(T*u i) +
      P.real {w | count T a i w < T*u i/2} := by
  let m := (T:ℝ)*u i
  have mp : 0 < m := mul_pos (by exact_mod_cast ht) hu
  let E := {w | count T a i w < m/2}
  have hm : MeasurableSet (miss T a i) := hp (measurableSet_singleton 0)
  have he : MeasurableSet E := hc measurableSet_Iio
  obtain ⟨f,ef⟩ := mass_indicator (P := P) hm
  obtain ⟨g,eg⟩ := mass_indicator (P := P) he
  have b := ((reg.ic i).const_mul 2).div_const m
  have h := integral_mono f (b.add g) (by
    intro w
    change (miss T a i).indicator (fun _ ↦ (1:ℝ)) w ≤
      2*charge T a (mark a i) w/m + E.indicator (fun _ ↦ (1:ℝ)) w
    have c : 0 ≤ charge T a (mark a i) w := by unfold charge; positivity
    have nn : 0 ≤ 2*charge T a (mark a i) w/m := by positivity
    by_cases h1 : w ∈ miss T a i
    · rw [Set.indicator_of_mem h1]
      by_cases h2 : w ∈ E
      · rw [Set.indicator_of_mem h2]; linarith
      rw [Set.indicator_of_notMem h2,add_zero]
      have lo : m/2 ≤ count T a i w := le_of_not_gt h2
      have miss0 : hits (mark a i w) (probes (List.range T) (a.rule w)
          (fun _ ↦ false) (a.noise w)) = 0 := by
        change paid _ _ _ _ = 0 at h1
        unfold paid at h1
        split at h1
        · assumption
        · exact False.elim (one_ne_zero h1)
      have z := (Nat.cast_le (α := ℝ)).mpr (star_cost _ _ _ _ miss0)
      push_cast at z
      apply (le_div_iff₀ mp).mpr
      unfold charge
      unfold count at lo
      linarith only [z,lo]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : w ∈ E <;> simp [h2] <;> linarith)
  rw [ef, integral_add' b g, integral_div, integral_const_mul, eg] at h
  exact h

theorem miss_compl (reg : Regular T P a u) (i : Nat) (hp : Measurable (probe T a i)) :
    1-P.real (miss T a i) = ∫ w, probe T a i w ∂P := by
  have hm : MeasurableSet (miss T a i) := hp (measurableSet_singleton 0)
  have e : (miss T a i).indicator (fun _ ↦ (1:ℝ)) = fun w ↦ 1 - probe T a i w := by
    funext w
    simp only [Set.indicator,miss,Set.mem_ofPred_eq,probe,paid]
    split <;> simp
  have z := (mass_indicator (P := P) hm).2
  rw [e,integral_sub (integrable_const _) (reg.ip i),integral_const,probReal_univ,one_smul] at z
  linarith only [z]

theorem zero_lower (reg : Regular T P a u) (J : Nat) (hp : ∀ i, Measurable (probe T a i)) :
    (∑ i ∈ Finset.range J, (1-P.real (miss T a i)))/2 ≤ ∫ w, charge T a zero w ∂P := by
  simp_rw [fun i ↦ miss_compl reg i (hp i)]
  have hi (i : Nat) (_ : i ∈ Finset.range J) := reg.ip i
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm _ (2:ℝ),← integral_finsetSum _ hi,
    ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ hi) (reg.iz.const_mul 2)
  intro w
  have d : ∀ p i j, mark a i w p = true → mark a j w p = true → i=j := by simp [mark]
  refine (paid_sum T J (a.rule w) (fun i ↦ mark a i w) (a.noise w) d).trans_eq ?_
  unfold charge zero
  ring

end
end C12.Star
