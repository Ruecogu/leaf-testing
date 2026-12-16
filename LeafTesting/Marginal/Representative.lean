import LeafTesting.Marginal.DirectLimit
namespace C12.Matrix.Ber
open Panels Marginal MeasureTheory Filter
noncomputable section

def oneStep (b : Bool) : Draw :=
  ⟨Unit,inferInstance,⟨fun _ ↦ 1,fun _ ↦ by simp,by simp⟩,
    fun _ ↦ if b then .ask .done .done else .skip .done⟩

theorem one_eval (b y : Bool) :
    eval (oneStep b) [y] (Panels.cost [y]) = Upper.mistake b y := by
  change (∑ _i : Unit, (1:ℝ) * Panels.cost [y]
    (play (if b then .ask .done .done else .skip .done) [y])) = _
  cases b <;> simp [play,Panels.cost]

theorem one_fits (s : Fin 1 → X) (d : ℕ) (_hd : 1 ≤ d) (b : Bool) :
    Fits d s (oneStep b) := by
  have ub : 1 ≤ paperEnvelope d 1 s := by
    unfold paperEnvelope
    have lg := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    have hc : (exhaustion (cutoff 1)).card = 1 := by
      simp [exhaustion,cutoff,Finset.range_one]
    apply le_add_of_le_of_nonneg _ (Real.sqrt_nonneg _)
    rw [hc,Real.le_sqrt (by norm_num) (by positivity)]
    push_cast
    linarith
  constructor
  · intro z ys hy
    obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp hy
    cases b <;> simp [hy,oneStep,play]
  intro y h
  apply le_trans _ ub
  have ey : List.ofFn y = [y 0] := by simp [List.ofFn_succ]
  rw [ey,labels_cost,one_eval]
  simp only [Fin.sum_univ_one]
  cases b <;> cases a : y 0 <;> cases p : predict h (s 0) <;>
    norm_num [Upper.mistake]

/-- Even for the same input, admissible comparison bounds do not identify an action law. -/
theorem fits_not_unique (s : Fin 1 → X) (d : ℕ) (hd : 1 ≤ d) :
    ∃ P Q : Draw, Fits d s P ∧ Fits d s Q ∧
      eval P [false] (Panels.cost [false]) ≠ eval Q [false] (Panels.cost [false]) := by
  refine ⟨_,_,one_fits s d hd false,one_fits s d hd true,?_⟩
  norm_num [one_eval,Upper.mistake]

theorem direct_family :
    ∃ (d : ℕ) (G : ∀ T : ℕ, (Fin T → X) → Draw), 1 ≤ d ∧ d ≤ 20 ∧
      Dim.HasDim predict (fun _ ↦ True) d ∧
      (∀ T, Admissible (direct (G T)) ∧ ∀ s, Fits d s (G T s)) ∧
      ∀ ν : Measure X, IsProbabilityMeasure ν →
        Tendsto (fun T ↦ worst (D T ν Shared.coin (direct (G T))) / scale T) atTop (nhds 0) ∧
        Tendsto (fun T ↦ V T ν / scale T) atTop (nhds 0) := by
  obtain ⟨d,dp,du,hd⟩ := dimension
  let G := fun T (s : Fin T → X) ↦ Classical.choose (fit_exists d hd dp s)
  have q (T) (s) : Fits d s (G T s) := Classical.choose_spec (fit_exists d hd dp s)
  exact ⟨d,G,dp,du,hd,fun T ↦ ⟨direct_legal _,q T⟩,fun ν _ ↦ direct_limit G q ν⟩

end
end C12.Matrix.Ber
