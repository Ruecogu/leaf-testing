import LeafTesting.LowerBound.BernoulliRegret
import LeafTesting.UpperBound.BernoulliTips
/- GridRisk and CorMain specialized to Ber.predict. -/
open MeasureTheory
noncomputable section
namespace C12.Matrix.Ber
open Upper OrderPolicy Sampling Dim Empirical
theorem grid_risk (T : Nat) (ht : 0<T) (a : List Nat → Online X) :
    (fun g ↦ gridAvg T T (fun l ↦ single T (toPool (toList (a l))) g)) ∈ risks .online T := by
  let ls := draws (List.range T) T
  have ne : ls ≠ [] := by
    apply List.ne_nil_of_length_pos
    unfold ls
    rw [draws_length, List.length_range]
    exact Nat.pow_pos ht
  let rule : Learner (Trial (List Nat) Unit) := fun z ↦ toPool (toList (a z.sample))
  refine ⟨Trial (List Nat) Unit, inferInstance, mix ls (Measure.dirac ()),
    mix_prob ls ne (Measure.dirac ()), rule, ?_, fun z ↦ ⟨a z.sample, rfl⟩, ?_⟩
  · intro xs hist r hr c l
    exact Set.to_countable _ |>.measurableSet
  · intro g
    let f := fun z ↦ single T (rule z) g
    have hm : Measurable f := of_sections f (fun l ↦
      (show Measurable (fun _ : Unit ↦ f ⟨l,()⟩) from measurable_const))
    have hi : ∀ l, Integrable (fun u ↦ f ⟨l,u⟩) (Measure.dirac ()) :=
      fun l ↦ integrable_const (μ := Measure.dirac ()) (f ⟨l,()⟩)
    rw [(mix_integral ls ne (Measure.dirac ()) f hm hi).2]
    change _ = ∫ _ : Unit, gridAvg T T (fun l ↦ single T (toPool (toList (a l))) g) ∂Measure.dirac ()
    rw [integral_const,
      probReal_univ, one_smul]


theorem online_bound (T d : Nat) (ht : start ≤ T) (hd : 1 ≤ d) (hu : d ≤ 20)
    (dim : HasDim predict (fun _ ↦ True) d) :
    ∃ f ∈ risks .online T, ∀ g, f g ≤ 3*Real.sqrt ((d:ℝ)*T*Real.log T) := by
  obtain ⟨γ,hg,gu,tune⟩ := tuning T d ht hd hu
  have tp : 0 < T := lt_of_lt_of_le (by decide : 0 < start) ht
  let M := masks T d
  let a := online T M γ
  refine ⟨_, grid_risk T tp a, ?_⟩
  rintro ⟨x,y⟩
  obtain ⟨i,hi,best⟩ := tips_best T d dim x y
  let b := forecast ((List.range T).map x)
  have follow : rs (List.range T) (fun j ↦ mistake (b j i) (y j)) =
      (Q predict x (List.range T) y : ℝ) := by
    simpa only [b,forecast,List.map_take] using best
  have h := path_bound T tp M i hi γ hg gu b y (List.range T) (fun _ ↦ 1) (fun _ ↦ by norm_num)
  rw [List.length_range,follow,pot_init] at h
  let q := (Q predict x (List.range T) y : ℝ)
  have rep (l : List Nat) : single T (toPool (toList (a l))) (x,y) =
      -q + path T M γ b y (List.range T) (fun _ ↦ 1) l := by
    unfold a
    unfold single
    rw [play_path,sub_eq_add_neg,add_comm]
  simp only [rep]
  rw [grid_add T T tp]
  apply le_trans _ tune
  have cancel : (T:ℝ)*(1/(T:ℝ)) = 1 := by
    have t : 0 < (T:ℝ) := by exact_mod_cast tp
    field_simp
  unfold q M at *
  linarith only [h,cancel]


theorem cor_main :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ 20 ∧ HasDim predict (fun _ ↦ True) d ∧
      ∀ T ≥ start,
      (127:ℝ)/8192 * Real.sqrt ((T:ℝ)*(⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) ≤ value .pool T ∧
      value .pool T ≤ value .list T ∧
      value .list T ≤ value .online T ∧
      value .online T ≤ 3 * Real.sqrt ((d:ℝ)*T*Real.log T) := by
  obtain ⟨d,hd,hu,dim⟩ := dimension
  exact ⟨d,hd,hu,dim,fun T ht ↦ lower_chain T ht _ (online_bound T d ht hd hu dim)⟩


end C12.Matrix.Ber
