import LeafTesting.Pointwise.ExpPoint

/- Port MissProbability and StarMiss with only the integrability hypotheses used
   in the exponential proof. In particular there is no pair-moment certificate. -/
namespace C12.Star
open MeasureTheory Adaptive
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω]


variable {T : Nat} {a : Run Ω} {P : Measure Ω} [IsProbabilityMeasure P] {u : Nat → ℝ}

private theorem mass_indicator_int {E : Set Ω} (hm : MeasurableSet E) :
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

theorem miss_bound_int (ic : ∀ i, Integrable (charge T a (mark a i)) P) (i : Nat) (ht : 0 < T) (hu : 0 < u i)
    (hp : Measurable (probe T a i)) (hc : Measurable (count T a i)) :
    P.real (miss T a i) ≤ 2*(∫ w, charge T a (mark a i) w ∂P)/(T*u i) +
      P.real {w | count T a i w < T*u i/2} := by
  let m := (T:ℝ)*u i
  have mp : 0 < m := mul_pos (by exact_mod_cast ht) hu
  let E := {w | count T a i w < m/2}
  have hm : MeasurableSet (miss T a i) := hp (measurableSet_singleton 0)
  have he : MeasurableSet E := hc measurableSet_Iio
  obtain ⟨f,ef⟩ := mass_indicator_int (P := P) hm
  obtain ⟨g,eg⟩ := mass_indicator_int (P := P) he
  have b := ((ic i).const_mul 2).div_const m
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

theorem miss_compl_int (ip : ∀ i, Integrable (probe T a i) P) (i : Nat) (hp : Measurable (probe T a i)) :
    1-P.real (miss T a i) = ∫ w, probe T a i w ∂P := by
  have hm : MeasurableSet (miss T a i) := hp (measurableSet_singleton 0)
  have e : (miss T a i).indicator (fun _ ↦ (1:ℝ)) = fun w ↦ 1 - probe T a i w := by
    funext w
    simp only [Set.indicator,miss,Set.mem_ofPred_eq,probe,paid]
    split <;> simp
  have z := (mass_indicator_int (P := P) hm).2
  rw [e,integral_sub (integrable_const _) (ip i),integral_const,probReal_univ,one_smul] at z
  linarith only [z]

theorem zero_lower_int (ip : ∀ i, Integrable (probe T a i) P)
    (iz : Integrable (charge T a zero) P) (J : Nat) (hp : ∀ i, Measurable (probe T a i)) :
    (∑ i ∈ Finset.range J, (1-P.real (miss T a i)))/2 ≤ ∫ w, charge T a zero w ∂P := by
  simp_rw [fun i ↦ miss_compl_int ip i (hp i)]
  have hi (i : Nat) (_ : i ∈ Finset.range J) := ip i
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm _ (2:ℝ),← integral_finsetSum _ hi,
    ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ hi) (iz.const_mul 2)
  intro w
  have d : ∀ p i j, mark a i w p = true → mark a j w p = true → i=j := by simp [mark]
  refine (paid_sum T J (a.rule w) (fun i ↦ mark a i w) (a.noise w) d).trans_eq ?_
  unfold charge zero
  ring

end
end C12.Star

namespace C12.Star
open Protocol Adaptive C12.Matrix Probe MeasureTheory Original
theorem star_miss_int {Ω : Type} [MeasurableSpace Ω] (T : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : (Fin T → Nat) → Ω → Policy)
    (hp : ∀ s, DecisionFibers (fun p ↦ MeasurableSet {ω | p ω}) (π s))
    (i : ℕ) (ht : 0 < T) :
    let P := joint T μ
    let a := experiment T extIndex π
    let m := T*geom.real {i}
    P.real (miss T a i) ≤ 2*(∫ w, charge T a (mark a i) w ∂P)/m + Real.exp (-m/8) := by
  intro P a m
  let : IsProbabilityMeasure (joint T μ) := mix_prob _ (ne _) (trialLaw μ geom T)
  have hu : 0 < geom.real {i} := by rw [geom_point]; positivity
  have ic := (experiment_integrable T extIndex π hp (joint T μ)).2.1
  refine (miss_bound_int (u := fun j ↦ geom.real {j}) ic i ht hu (probe_meas T π hp i) (count_meas T π i)).trans
    (add_le_add le_rfl ?_)
  rw [count_law]
  have q := measure_tail geom T (fun j => decide (i = j)) (1/2) (by norm_num)
  have e : {x | decide (i = x) = true} = ({i} : Set ℕ) := by ext x; simp [eq_comm]
  dsimp only at q
  rw [e,show (1-1/2)*geom.real {i}*T = m/2 by unfold m; ring,
    show -geom.real {i}*T*(1/2)^2/2 = -m/8 by unfold m; ring] at q
  exact q
end C12.Star

namespace C12.Matrix.Ber
open C12.Star MeasureTheory Protocol Filter
theorem pure_exp_point_iid :
    ∃ (ν : Measure X) (o : H), IsProbabilityMeasure ν ∧ (∀ y, predict o y = false) ∧
      ∀ (Ω : ℕ → Type) [∀ T, MeasurableSpace (Ω T)]
        (μ : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (μ T)]
        (A : ∀ T, Learner (Ω T)), (∀ T, Admissible (A T)) →
        (∀ h, Tendsto (fun T => D T ν (μ T) (A T) h / T) atTop (nhds 0)) →
        Tendsto (fun T => D T ν (μ T) (A T) o) atTop atTop := by
  obtain ⟨x,h,o,_,pos,neg⟩ := star_support
  refine ⟨geom.map x,o,⟨by rw [Measure.map_apply (measurable_of_countable x) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩,neg,?_⟩
  intro Ω ms μ prob A legal sub
  have ed (T : ℕ) (g : H) := (risk_eq_D x T (μ T) (A T) (legal T) g).symm
  simp only [ed] at sub ⊢
  let π := fun T => onStar x T (A T)
  have hp (T) (s) : DecisionFibers (fun p => MeasurableSet {ω | p ω}) (π T s) := legal T _
  let a := fun T => experiment T extIndex (π T)
  have eq (T) (g : H) :
      risk x T (μ T) (A T) g = ∫ w, charge T (a T)
        (fun z => predict g ∘ x ∘ extIndex z.coin.1) w ∂joint T (μ T) :=
    (charge_integral T extIndex (π T) (hp T) (trialLaw (μ T) geom T)
      (fun s => predict g ∘ x ∘ extIndex s)).symm
  have base (T) : (fun z : Space T (Ω T) => predict o ∘ x ∘ extIndex z.coin.1) = zero := by
    funext z j
    exact neg _
  simp only [eq,base]
  have probJoint (T) : IsProbabilityMeasure (joint T (μ T)) :=
    mix_prob _ (Probe.ne _) (trialLaw (μ T) geom T)
  apply miss_limit (fun T i ↦ (joint T (μ T)).real (miss T (a T) i))
  · intro i
    apply miss_vanish _ (fun T ↦ ∫ w, charge T (a T) (mark (a T) i) w ∂joint T (μ T))
      (geom.real {i}) (by rw [geom_point]; positivity) (fun _ ↦ measureReal_nonneg)
      (fun T ht ↦ star_miss_int T (μ T) (π T) (hp T) i ht)
    have row (T) : (fun z : Space T (Ω T) => predict (h i) ∘ x ∘ extIndex z.coin.1) = mark (a T) i := by
      funext z j
      exact pos i _
    simpa only [eq,row] using sub (h i)
  · intro J T
    obtain ⟨ip,_,iz⟩ := experiment_integrable T extIndex (π T) (hp T) (joint T (μ T))
    exact zero_lower_int ip iz J (probe_meas T (π T) (hp T))
end C12.Matrix.Ber
