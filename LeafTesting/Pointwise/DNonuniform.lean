import LeafTesting.Pointwise.DNonuniformRisk
namespace C12.Matrix.Ber.Delayed
open C12.Star MeasureTheory Protocol Filter Marginal
noncomputable section

private theorem eventual_scale (c : ℝ) (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, 0 < scale T ∧ scale T ≤ T*c := by
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (2/c^2)), eventually_gt_atTop (1:ℕ)] with T h hi
  have tp : (1:ℝ) < T := by exact_mod_cast hi
  have pp : (0:ℝ) < T := by linarith
  have a := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr pp)
  rw [Real.log_sqrt pp.le] at a
  have b := (div_le_iff₀ (sq_pos_of_pos hc)).mp (show 2/c^2 ≤ Real.sqrt T from h)
  have l : Real.log T ≤ T*c^2 := by
    have d := mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg (T:ℝ))
    rw [← mul_assoc,← pow_two,Real.sq_sqrt pp.le] at d
    linarith
  have := Real.log_pos tp
  unfold scale
  refine ⟨by positivity,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  linarith only [mul_le_mul_of_nonneg_left l pp.le]

private def growTime (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | j+1 => max (a (j+1)) (growTime a j + 1)

theorem schedule :
    ∃ m t : ℕ → ℕ, Tendsto m atTop atTop ∧ (∀ T, 0 < m T) ∧ StrictMono t ∧
      ∀ j, m (t j) = j+1 ∧ 0 < scale (t j) ∧ scale (t j) ≤ t j * (1/2:ℝ)^(j+1) := by
  choose b hb using fun j : ℕ => eventually_atTop.mp (eventual_scale ((1/2:ℝ)^(j+1)) (by positivity))
  let t := growTime b
  have high (j) : b j ≤ t j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_left _ _
  have mono : StrictMono t := strictMono_nat_of_lt_succ fun j =>
    Nat.lt_of_succ_le (le_max_right _ _)
  have ex (T : ℕ) : ∃ j, T ≤ t j := ⟨T,mono.id_le T⟩
  let m := fun T => Nat.find (ex T) + 1
  refine ⟨m,t,?_,fun T => Nat.succ_pos _,mono,?_⟩
  · apply tendsto_atTop.2
    intro j
    filter_upwards [eventually_ge_atTop (t j)] with T h
    exact le_trans (mono.le_iff_le.mp (h.trans (Nat.find_spec (ex T)))) (Nat.le_succ _)
  · intro j
    refine ⟨?_,hb j _ (high j)⟩
    exact congrArg Nat.succ (le_antisymm (Nat.find_min' (ex (t j)) (le_refl _))
      (mono.le_iff_le.mp (Nat.find_spec (ex (t j)))))

/-- For every enumeration, a single fixed distribution defeats the uniform rate
    of the prefix elimination family, despite its pointwise guarantee. -/
theorem nonuniform (a : ℕ → H) (onto : Function.Surjective a) :
    ∃ (m t : ℕ → ℕ) (ν : Measure X) (h : ℕ → H),
      Tendsto m atTop atTop ∧ (∀ T, 0 < m T) ∧ StrictMono t ∧ IsProbabilityMeasure ν ∧
      (∀ T, Admissible (learn a (m T))) ∧
      (∀ g : H, ∀ᶠ T in atTop, ∀ ρ : Measure X, IsProbabilityMeasure ρ →
        D T ρ (Measure.dirac ()) (learn a (m T)) g ≤ 2/3*((m T:ℝ)-1)) ∧
      (∀ j, scale (t j) ≤ t j * (1/2:ℝ)^(j+1) ∧ t j * (1/2:ℝ)^(j+1) ≤
        D (t j) ν (Measure.dirac ()) (learn a (m (t j))) (h j)) ∧
      ¬ Tendsto (fun T => (⨆ g, D T ν (Measure.dirac ()) (learn a (m T)) g) /
        scale T) atTop (nhds 0) := by
  obtain ⟨m,t,hm,mp,mt,sel⟩ := schedule
  obtain ⟨x,h,_,p,s⟩ := missed_support a
  let ν := geom.map x
  have pr : IsProbabilityMeasure ν :=
    ⟨by rw [show ν = geom.map x from rfl,Measure.map_apply (measurable_of_countable x)
      MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have l (j) : t j * (1/2:ℝ)^(j+1) ≤
      D (t j) ν (Measure.dirac ()) (learn a (m (t j))) (h j) := by
    rw [(sel j).1]
    exact delayed_cost a x h p s j (t j)
  refine ⟨m,t,ν,h,hm,mp,mt,pr,fun T => legal a _,upper a onto m hm,
    fun j => ⟨(sel j).2.2,l j⟩,?_⟩
  intro small
  obtain ⟨j,hj⟩ := ((small.comp mt.tendsto_atTop).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1))).exists
  have hf : D (t j) ν (Measure.dirac ()) (learn a (m (t j))) ∈ Ber.achievable (t j) ν :=
    ⟨Unit,inferInstance,Measure.dirac (),inferInstance,_,legal a _,rfl⟩
  have u := ((sel j).2.2.trans (l j)).trans (Ber.below hf (h j))
  exact (not_lt_of_ge ((one_le_div (sel j).2.1).mpr u)) hj

end
end C12.Matrix.Ber.Delayed
