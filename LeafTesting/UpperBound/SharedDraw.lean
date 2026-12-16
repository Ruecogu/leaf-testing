import LeafTesting.UpperBound.SharedSeed
namespace C12.Shared
open MeasureTheory Original Panels Set
open scoped Classical
variable {A : Type} [Fintype A] (P : Law A)

omit [Fintype A] in
private theorem const_set (a : A) (E : Set A) :
    MeasurableSet ((fun _ : ℝ ↦ a) ⁻¹' E) := by
  by_cases h : a ∈ E
  · convert MeasurableSet.univ (α := ℝ) using 1
    ext; simp [h]
  · convert MeasurableSet.empty (α := ℝ) using 1
    ext; simp [h]

private theorem intervals (a₀ : A) (s : Finset A) :
    ∃ g : ℝ → A, (∀ E : Set A, MeasurableSet (g ⁻¹' E)) ∧
      ∀ f : A → ℝ, Integrable (fun z ↦ f (g z)) (segment 0 (∑ i ∈ s, P.w i)) ∧
        (∫ z, f (g z) ∂segment 0 (∑ i ∈ s, P.w i)) = ∑ i ∈ s, P.w i * f i := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ a₀,?_,?_⟩
    · intro E; exact const_set a₀ E
    · intro f
      simp [integral_const,mass (le_refl (0:ℝ))]
  | @insert a s ha ih =>
    obtain ⟨g,m,q⟩ := ih
    let c := ∑ i ∈ s, P.w i
    have lo : 0 ≤ c := Finset.sum_nonneg fun i _ ↦ P.nn i
    have hi : c ≤ P.w a + c := le_add_of_nonneg_left (P.nn a)
    let t := fun z : ℝ ↦ if z ≤ c then g z else a
    refine ⟨t,?_,?_⟩
    · intro E
      have e : t ⁻¹' E = (Iic c ∩ g ⁻¹' E) ∪ (Ioi c ∩ (fun _ : ℝ ↦ a) ⁻¹' E) := by
        ext z
        by_cases hz : z ≤ c <;> simp [t,hz,not_le.symm]
      rw [e]
      exact (measurableSet_Iic.inter (m E)).union (measurableSet_Ioi.inter (const_set a E))
    intro f
    have L : (fun z ↦ f (t z)) =ᵐ[segment 0 c] fun z ↦ f (g z) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      simp [t,hz.2]
    have R : (fun z ↦ f (t z)) =ᵐ[segment c (P.w a+c)] fun _ ↦ f a := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      simp [t,not_le.mpr hz.1]
    have il := (q f).1.congr L.symm
    have ir := (integrable_const (f a)).congr R.symm
    rw [Finset.sum_insert ha,Finset.sum_insert ha,split lo hi]
    refine ⟨il.add_measure ir,?_⟩
    rw [integral_add_measure il ir,integral_congr_ae L,integral_congr_ae R,
      integral_const,mass hi,smul_eq_mul,add_sub_cancel_right,add_comm]
    exact congrArg (P.w a * f a + ·) (q f).2

theorem simulate :
    ∃ g : ℝ → A, (∀ E : Set A, MeasurableSet (g ⁻¹' E)) ∧
      ∀ f : A → ℝ, Integrable (fun z ↦ f (g z)) coin ∧
        (∫ z, f (g z) ∂coin) = P.avg f := by
  have hn : Nonempty A := by
    by_contra! h
    have := P.norm
    simp at this
  obtain ⟨g,h,q⟩ := intervals P (Classical.arbitrary A) Finset.univ
  rw [P.norm] at q
  exact ⟨g,h,q⟩
end C12.Shared
