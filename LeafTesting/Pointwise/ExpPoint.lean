import LeafTesting.Pointwise.StarMiss
import LeafTesting.Pointwise.BerStarLaw
namespace C12.Star
open MeasureTheory Filter

theorem miss_vanish (P D : ℕ → ℝ) (u : ℝ) (hu : 0 < u)
    (nn : ∀ T, 0 ≤ P T)
    (b : ∀ T : ℕ, 0 < T → P T ≤ 2*D T/(T*u) + Real.exp (-(T*u)/8))
    (sub : Tendsto (fun T ↦ D T / T) atTop (nhds 0)) :
    Tendsto P atTop (nhds 0) := by
  have l : Tendsto (fun T : ℕ ↦ 2*D T/(T*u)) atTop (nhds 0) := by
    have e (T : ℕ) : 2*D T/(T*u) = 2*(D T/T)/u := by ring
    simp_rw [e]
    simpa using (sub.const_mul 2).div_const u
  have a : Tendsto (fun T : ℕ ↦ -((T:ℝ)*u)/8) atTop atBot := by
    have h : Tendsto (fun T : ℕ ↦ (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simp only [neg_div,tendsto_neg_atBot_iff]
    exact (h.atTop_mul_const hu).atTop_div_const (by norm_num : (0:ℝ)<8)
  have v : Tendsto (fun T : ℕ ↦ 2*D T/(T*u) + Real.exp (-(T*u)/8)) atTop (nhds 0) := by
    simpa only [add_zero,Function.comp_def] using l.add (Real.tendsto_exp_atBot.comp a)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
  · exact Eventually.of_forall nn
  · exact (eventually_gt_atTop 0).mono b

/-- For every fixed J the lower bound itself converges to J/2. -/
theorem miss_sum_limit (P : ℕ → ℕ → ℝ)
    (vanish : ∀ i, Tendsto (fun T ↦ P T i) atTop (nhds 0)) (J : ℕ) :
    Tendsto (fun T ↦ (∑ i ∈ Finset.range J, (1-P T i))/2) atTop (nhds ((J:ℝ)/2)) := by
  have q : Tendsto (fun T ↦ ∑ i ∈ Finset.range J, (1-P T i)) atTop
      (nhds (∑ _i ∈ Finset.range J, ((1:ℝ)-0))) :=
    tendsto_finsetSum _ (fun i _ ↦ tendsto_const_nhds.sub (vanish i))
  simpa using q.div_const 2

theorem miss_limit (P : ℕ → ℕ → ℝ) (Z : ℕ → ℝ)
    (vanish : ∀ i, Tendsto (fun T ↦ P T i) atTop (nhds 0))
    (lower : ∀ J T, (∑ i ∈ Finset.range J, (1-P T i))/2 ≤ Z T) :
    Tendsto Z atTop atTop := by
  apply tendsto_atTop.2
  intro x
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*x)
  have lt : x < (J:ℝ)/2 := by linarith
  filter_upwards [(miss_sum_limit P vanish J).eventually (lt_mem_nhds lt)] with T ht
  exact le_trans (le_of_lt ht) (lower J T)

end C12.Star
namespace C12.Matrix.Ber
open C12.Star MeasureTheory Protocol Filter
theorem exp_point_iid :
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
      (fun T ht ↦ star_miss T (μ T) (π T) (hp T) i ht)
    have row (T) : (fun z : Space T (Ω T) => predict (h i) ∘ x ∘ extIndex z.coin.1) = mark (a T) i := by
      funext z j
      exact pos i _
    simpa only [eq,row] using sub (h i)
  · intro J T
    exact zero_lower (regular T (μ T) _ (hp T)) J (probe_meas T (π T) (hp T))
end C12.Matrix.Ber
