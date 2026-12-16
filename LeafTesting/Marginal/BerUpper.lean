import LeafTesting.Marginal.BerDraw
import LeafTesting.LowerBound.BernoulliRegret
namespace C12.Matrix.Ber
open Panels Marginal Original Empirical OrderPolicy MeasureTheory Filter
noncomputable section
variable {T d : ℕ} (P : Lottery T)
theorem by_label (hp : Guarantee d P) (x : ℕ → X) (y : ℕ → Bool) (h : H) :
    P.law.avg (fun z => (fixedLoss (List.range T) (rule P z ((List.range T).map x)) y : ℝ)) ≤
      (errors (List.range T) (predict h ∘ x) y : ℝ) + paperEnvelope d T (fun j => x j) := by
  let s := fun j : Fin T => x j
  let v := fun j : Fin T => y j
  have e (z : P.A) : (fixedLoss (List.range T) (rule P z ((List.range T).map x)) y : ℝ) =
      Panels.cost (List.ofFn v) (play (P.tree z s) (List.ofFn v)) := by
    unfold rule
    rw [plan_score,decode_eq,range_map T y]
    · rw [List.length_range,decode_eq]
      exact P.valid _ _
  have g := hp s v h
  rw [game_cost T x y h] at g
  rw [show (fun z => (fixedLoss (List.range T) (rule P z ((List.range T).map x)) y : ℝ)) =
    (fun z => Panels.cost (List.ofFn v) (play (P.tree z s) (List.ofFn v))) from funext e]
  exact (sub_le_iff_le_add'.mp g)

theorem empirical_bound [MeasurableSpace P.A] [MeasurableSingletonClass P.A] (hp : Guarantee d P)
    (x : ℕ → X) (y : ℕ → Bool) :
    (∫ z, single T (rule P z) (x,y) ∂P.law.measure) ≤ paperEnvelope d T (fun j => x j) := by
  rw [P.law.mean_eq]
  let f := fun z => (fixedLoss (List.range T) (rule P z ((List.range T).map x)) y : ℝ)
  let c := (Q predict x (List.range T) y : ℝ)
  change P.law.avg (fun z => f z - c) ≤ _
  have b : P.law.avg f ≤ c + paperEnvelope d T (fun j => x j) :=
    by_label P hp x y (best predict x (List.range T) y)
  simp only [Original.Law.avg,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,P.law.norm,one_mul]
  exact sub_le_iff_le_add'.mpr b

theorem seed_risk {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Original.Law A) (T d : ℕ) (ht : 0 < T) (L : Learner A) (ν : Measure X)
    [IsProbabilityMeasure ν] (h : H)
    (b : ∀ s : Fin T → X, P.avg (fun z => Elim.excess (List.range T) (act T L s z)
      (predict h ∘ Elim.extendInput s)) ≤ envelope d T s) :
    D T ν P.measure L h ≤ (∫ s, envelope d T s ∂Measure.pi (fun _ : Fin T => ν)) := by
  have := P.measure_prob
  let μ := Measure.pi (fun _ : Fin T ↦ ν)
  let f := fun w : (Fin T → X) × A ↦ Elim.excess (List.range T) (act T L w.1 w.2)
    (predict h ∘ Elim.extendInput w.1)
  have nn (w) : 0 ≤ f w := (Star.excess_bounds _ _ _).1
  have joint : Integrable f (μ.prod P.measure) :=
    Star.excess_int T (act T L) (by
      intro s hist rem ne c
      exact (Set.to_countable _).measurableSet) _ (fun s ↦ predict h ∘ Elim.extendInput s)
  have section_int (s : Fin T → X) : Integrable (fun z ↦ f (s,z)) P.measure := by
    apply (integrable_const (μ := P.measure) (T:ℝ)).mono'
      (measurable_of_countable _).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (nn _)]
    exact (Star.excess_bounds _ _ _).2
  have env := (envelope_mean ν d T ht).1
  have en (s : Fin T → X) : 0 ≤ envelope d T s :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  change (∫ w, f w ∂μ.prod P.measure) ≤ ∫ s, envelope d T s ∂μ
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg en)).mp
  rw [ofReal_integral_eq_lintegral_ofReal joint (Filter.Eventually.of_forall nn),
    ofReal_integral_eq_lintegral_ofReal env (Filter.Eventually.of_forall en),
    lintegral_prod _ (measurable_of_countable _).aemeasurable]
  apply lintegral_mono
  intro s
  dsimp only
  rw [← ofReal_integral_eq_lintegral_ofReal (section_int s)
    (Filter.Eventually.of_forall (fun z ↦ nn (s,z))), P.mean_eq]
  exact ENNReal.ofReal_le_ofReal (b s)


theorem panel_limit (ν : Measure X) [IsProbabilityMeasure ν] (d : ℕ) (f : ℕ → H → ℝ)
    (legal : ∀ T, 0 < T → f T ∈ achievable T ν)
    (bound : ∀ T, 0 < T → ∀ h,
      f T h ≤ (∫ s, envelope d T s ∂Measure.pi (fun _ : Fin T => ν))) :
    Tendsto (fun T => worst (f T) / scale T) atTop (nhds 0) ∧
    Tendsto (fun T => V T ν / scale T) atTop (nhds 0) := by
  have hw : Tendsto (fun T => worst (f T) / scale T) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (envelope_limit ν d) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with T ht
      let h := Classical.arbitrary H
      exact div_nonneg (((bounds (legal T ht) h).1).trans (below (legal T ht) h)) (Real.sqrt_nonneg _)
    · filter_upwards [eventually_gt_atTop 0] with T ht
      exact div_le_div_of_nonneg_right (ciSup_le (bound T ht)) (Real.sqrt_nonneg _)
  refine ⟨hw,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw ?_ ?_⟩
  · filter_upwards with T
    exact div_nonneg (range_V T ν).1 (Real.sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with T ht
    exact div_le_div_of_nonneg_right (value_upper (legal T ht) (below (legal T ht)))
      (Real.sqrt_nonneg _)


local instance seedSpace (P : Lottery T) : MeasurableSpace P.A := ⊤
local instance seedSingleton (P : Lottery T) : MeasurableSingletonClass P.A := ⟨fun _ => trivial⟩

def performance (P : Lottery T) (ν : Measure X) := D T ν P.law.measure (rule P)

theorem admissible (P : Lottery T) : Admissible (rule P) := by
  intro xs hist rem h c
  exact trivial

theorem achieved (P : Lottery T) (ν : Measure X) : performance P ν ∈ achievable T ν :=
  ⟨P.A,inferInstance,P.law.measure,P.law.measure_prob,rule P,admissible P,rfl⟩

theorem panel_bound (P : Lottery T) (hp : Guarantee d P) (ν : Measure X) [IsProbabilityMeasure ν]
    (ht : 0 < T) (h : H) :
    performance P ν h ≤ ∫ s, envelope d T s ∂Measure.pi (fun _ : Fin T => ν) := by
  apply seed_risk P.law T d ht (rule P) ν h
  intro s
  apply seed_noise
  intro y
  have eq : (fun j : Fin T => Elim.extendInput s j) = s := by
    funext i
    simp [Elim.extendInput]
  have b := by_label P hp (Elim.extendInput s) y h
  rw [eq] at b
  exact b.trans (add_le_add le_rfl (paper_le d T s))

theorem exact_marginal :
    ∃ (d : ℕ) (G : ∀ T, Lottery T), 1 ≤ d ∧ d ≤ 20 ∧
      Dim.HasDim predict (fun _ => True) d ∧
      (∀ T, Admissible (rule (G T)) ∧
        (∀ z, Regret.Allows .list (rule (G T) z)) ∧
        (∀ (x : ℕ → X) (y : ℕ → Bool),
          (∫ z, single T (rule (G T) z) (x,y) ∂(G T).law.measure) ≤
            paperEnvelope d T (fun i => x i))) ∧
      ∀ ν : Measure X, IsProbabilityMeasure ν →
        (∀ T, performance (G T) ν ∈ achievable T ν) ∧
        Tendsto (fun T => worst (performance (G T) ν) / scale T) atTop (nhds 0) ∧
        Tendsto (fun T => V T ν / scale T) atTop (nhds 0) := by
  obtain ⟨d,dp,du,hd⟩ := dimension
  let G := fun T => Classical.choose (public_draw T d hd dp)
  have ok (T) : Guarantee d (G T) := Classical.choose_spec (public_draw T d hd dp)
  refine ⟨d,G,dp,du,hd,fun T => ⟨admissible _,?_,empirical_bound _ (ok T)⟩,?_⟩
  · intro z
    exact ⟨policyOf (fun xs => (G T).tree z (decode T xs)),rfl⟩
  intro ν pr
  exact ⟨fun T => achieved _ ν,panel_limit ν d (fun T => performance (G T) ν)
    (fun T _ => achieved _ ν) (fun T ht => panel_bound _ (ok T) ν ht)⟩

end
end C12.Matrix.Ber
