import LeafTesting.Marginal.MarginalValue
import LeafTesting.Construction.BinaryMoment
namespace C12.Marginal
open C12.Matrix MeasureTheory
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν]

private abbrev lowLaw (T : Nat) := (Measure.pi (fun _ : Fin T => ν)).prod μ

private def coordHit {T : Nat} (b : X → Bool) (j : Fin T) (w : (Fin T → X) × Ω) : ℝ :=
  if b (w.1 j) = true then 1 else 0

private theorem rect_integral (T : Nat) (b : X → Bool) (s : Finset (Fin T))
    (f : (Fin T → X) × Ω → ℝ)
    (eq : ∀ w, f w = if ∀ j ∈ s, b (w.1 j) = true then 1 else 0) :
    Integrable f (lowLaw μ ν T) ∧
      (∫ w, f w ∂lowLaw μ ν T) = (ν.real {x | b x = true})^s.card := by
  let A : Set (Fin T → X) := (s : Set (Fin T)).pi (fun _ => {x | b x = true})
  let E : Set ((Fin T → X) × Ω) := A ×ˢ Set.univ
  have hm : MeasurableSet E := (Set.to_countable A).measurableSet.prod MeasurableSet.univ
  have fe : f = E.indicator (fun _ => (1:ℝ)) := by
    funext w
    rw [eq]
    simp [E,A,Set.indicator,Set.mem_pi]
  have hf : Measurable f := fe.symm ▸ (measurable_const.indicator hm)
  have hp (w) : 0 ≤ f w := by rw [eq]; split <;> norm_num
  constructor
  · refine (integrable_const (μ := lowLaw μ ν T) (1 : ℝ)).mono'
      hf.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro w
    rw [eq]
    split <;> simp
  have e : (fun w => ENNReal.ofReal (f w)) = E.indicator (fun _ => (1 : ENNReal)) := by
    funext w
    rw [fe]
    by_cases h : w ∈ E <;> simp [h]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp)
    hf.aestronglyMeasurable, e, lintegral_indicator hm, lintegral_const]
  simp only [Measure.restrict_apply_univ, one_mul, E, A, lowLaw, Measure.prod_prod,
    Measure.pi_pi_finset, measure_univ, mul_one, Finset.prod_const, ENNReal.toReal_pow, Measure.real]

private theorem coord_mean (T : Nat) (b : X → Bool) (j : Fin T) :
    Integrable (coordHit b j) (lowLaw μ ν T) ∧
      (∫ w, coordHit b j w ∂lowLaw μ ν T) = ν.real {x | b x = true} := by
  simpa using rect_integral μ ν T b {j} (coordHit b j) (by intro w; simp [coordHit])

private theorem coord_pair (T : Nat) (b : X → Bool) (j k : Fin T) (hne : j ≠ k) :
    Integrable (fun w => coordHit b j w * coordHit b k w) (lowLaw μ ν T) ∧
      (∫ w, coordHit b j w * coordHit b k w ∂lowLaw μ ν T) = (ν.real {x | b x = true})^2 := by
  simpa [hne] using rect_integral μ ν T b {j,k} (fun w => coordHit b j w * coordHit b k w)
    (by intro w; by_cases h : b (w.1 j) = true <;> simp [coordHit,h])


private theorem hits_sum (r : Nat → Bool) (T : Nat) :
    (hits r (List.range T) : ℝ) = ∑ j ∈ Finset.range T, if r j then (1:ℝ) else 0 := by
  induction T with
  | zero => simp [hits]
  | succ T ih =>
    unfold hits at *
    rw [List.range_succ,List.filter_append,List.length_append,Nat.cast_add,ih,Finset.sum_range_succ]
    cases h : r T <;> simp [h]

private theorem tail_moment {W : Type} [MeasurableSpace W] (P : Measure W)
    [IsProbabilityMeasure P] (N f : W → ℝ) (m : ℝ) (hm : 96 ≤ m)
    (a : Integrable N P) (c : (∫ w, N w ∂P) = m) (d : Integrable (fun w => N w ^ 2) P)
    (e : (∫ w, N w ^ 2 ∂P) ≤ m+m^2) (fi : Integrable f P)
    (bad : ∀ w, f w = 0 ∨ (f w = 1 ∧ 3*N w ≤ 2*m)) :
    (∫ w, f w ∂P) ≤ 1/8 := by
  have z := integral_mono (fi.const_mul (8*m))
    ((d.sub (a.const_mul (2*m))).add (integrable_const (m^2))) (by
      intro w
      change 8*m*f w ≤ N w^2 - 2*m*N w + m^2
      rcases bad w with h | ⟨h,g⟩
      · rw [h]; nlinarith [sq_nonneg (N w - m)]
      · rw [h]
        have q : (m/3)^2 ≤ (m-N w)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
        nlinarith [mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ m-96 by linarith)])
  simp only [Pi.add_apply, Pi.sub_apply] at z
  have di : Integrable (fun x ↦ N x ^ 2 - 2*m*N x) P := d.sub (a.const_mul (2*m))
  rw [integral_add di (integrable_const (m^2)),
    integral_sub d (a.const_mul (2*m)), integral_const_mul, integral_const_mul,
    c,integral_const,probReal_univ,one_smul] at z
  apply le_of_mul_le_mul_left _ (by linarith : 0 < m)
  linarith

theorem low_count (T n : Nat) (hn : 128 ≤ n) (ν : Measure X) [IsProbabilityMeasure ν]
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b : X → Bool) (h : (3:ℝ)*n ≤ 4*T*ν.real {x | b x = true}) :
    let P := (Measure.pi (fun _ : Fin T => ν)).prod μ
    let f := fun w : (Fin T → X) × Ω ↦
      if 2*hits (b ∘ Elim.extendInput w.1) (List.range T) < n then (1:ℝ) else 0
    Integrable f P ∧ (∫ w, f w ∂P) ≤ 1/8 := by
  intro P f
  let y := fun j (w : (Fin T → X) × Ω) ↦ if b (Elim.extendInput w.1 j) then (1:ℝ) else 0
  have eq (j : ℕ) (hj : j < T) : y j = coordHit b (⟨j,hj⟩ : Fin T) (Ω := Ω) := by
    funext w
    simp [y, Elim.extendInput,hj,coordHit]
  have m := Star.binary_moment P T y (ν.real {x | b x = true})
    (by intro i hi w; unfold y; split <;> simp)
    (by intro i hi; rw [eq i hi]; exact coord_mean μ ν T b _)
    (by intro i hi j hj ne; rw [eq i hi,eq j hj]; exact coord_pair μ ν T b _ _ (fun he => ne (congrArg Fin.val he)))
  have fm : Measurable f :=
    (measurable_of_countable (fun s : Fin T → X =>
      if 2*hits (b ∘ Elim.extendInput s) (List.range T) < n then (1:ℝ) else 0)).comp measurable_fst
  have fi : Integrable f P := by
    refine (integrable_const (μ := P) (1:ℝ)).mono' fm.aestronglyMeasurable
      (Filter.Eventually.of_forall ?_)
    intro w
    unfold f
    split <;> simp
  have hn' : (128:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨a,c,d,e⟩ := m
  refine ⟨fi, tail_moment P _ f _ (by linarith) a c d e fi ?_⟩
  intro w
  change f w = 0 ∨ (f w = 1 ∧
    3*(∑ j ∈ Finset.range T, if (b ∘ Elim.extendInput w.1) j then (1:ℝ) else 0) ≤ _)
  rw [← hits_sum]
  unfold f
  split
  · rename_i lt
    have u : (2:ℝ)*hits (b ∘ Elim.extendInput w.1) (List.range T) < n := by exact_mod_cast lt
    exact Or.inr ⟨rfl,by linarith⟩
  · exact Or.inl rfl

end
end C12.Marginal
