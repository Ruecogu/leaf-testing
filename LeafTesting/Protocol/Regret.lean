import LeafTesting.LowerBound.PoolTheorem
import LeafTesting.LowerBound.OrderLoss
open MeasureTheory
noncomputable section
namespace C12.Regret
open C12.Matrix Protocol Empirical OrderPolicy

abbrev Game := (Nat → X) × (Nat → Bool)
abbrev Risk := Game → ℝ

inductive Mode | pool | list | online

def Allows (m : Mode) (policy : List X → Policy) : Prop :=
  match m with
  | .pool => True
  | .list => ∃ a : PublicList X, policy = toPool a
  | .online => ∃ a : Online X, policy = toPool (toList a)

def single (T : Nat) (policy : List X → Policy) (g : Game) : ℝ :=
  (fixedLoss (List.range T) (policy ((List.range T).map g.1)) g.2 : ℝ) -
    Q predict g.1 (List.range T) g.2

def risks (m : Mode) (T : Nat) : Set Risk :=
  {f | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (rule : Learner Ω), Admissible rule ∧ (∀ ω, Allows m (rule ω)) ∧
    ∀ g, f g = ∫ ω, single T (rule ω) g ∂μ}

def worst (f : Risk) := ⨆ g, f g
def value (m : Mode) (T : Nat) := sInf (worst '' risks m T)

theorem error_le (xs : List Nat) (p y : Nat → Bool) : errors xs p y ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    simp only [errors,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    split <;> omega

theorem loss_eq (xs : List Nat) (π : Policy) (y : Nat → Bool) :
    fixedLoss xs π y = Trace.learner y (fun _ ↦ 0) (Adaptive.play xs π y (fun _ ↦ 0)) := by
  have e : labels y (fun _ ↦ 0) = y := by funext j; simp [labels,Loss.label]
  have a := fixedLoss_eq xs π y (fun _ ↦ 0)
  rwa [e] at a

theorem single_bounds (T : Nat) (policy : List X → Policy) (g : Game) :
    -(T:ℝ) ≤ single T policy g ∧ single T policy g ≤ (T:ℝ) := by
  let xs := List.range T
  let π := policy (xs.map g.1)
  have l : fixedLoss xs π g.2 ≤ T := by
    rw [loss_eq]
    exact (learner_le_fuel _ _ _ _ _ _).trans (Nat.le_of_eq (List.length_range))
  have q : Q predict g.1 xs g.2 ≤ T := (error_le _ _ _).trans (Nat.le_of_eq List.length_range)
  change -(T:ℝ) ≤ (fixedLoss xs π g.2:ℝ) - Q predict g.1 xs g.2 ∧
    (fixedLoss xs π g.2:ℝ) - Q predict g.1 xs g.2 ≤ T
  constructor
  · exact le_trans (neg_le_neg (Nat.cast_le.mpr q)) (by have := Nat.cast_nonneg (α := ℝ) (fixedLoss xs π g.2); linarith)
  · exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr l)

theorem single_int {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Nat) (rule : Learner Ω) (hr : Admissible rule) (g : Game) :
    Integrable (fun ω ↦ single T (rule ω) g) μ := by
  let xs := List.range T
  let π := fun ω ↦ rule ω (xs.map g.1)
  have m : Measurable (fun ω ↦ (fixedLoss xs (π ω) g.2 : ℝ)) := by
    simp only [loss_eq]
    have ops : EventOps (fun a : Ω → Prop ↦ MeasurableSet {ω | a ω}) :=
      ⟨MeasurableSet.univ,MeasurableSet.empty,fun a b ↦ a.inter b,fun a b ↦ a.union b⟩
    intro s _
    exact learner_preimage ops π (hr _) g.2 (fun _ ↦ 0) xs.length [] xs (fun j ↦ (j:ℝ) ∈ s)
  apply (integrable_const (μ := μ) (T:ℝ)).mono' ((m.sub measurable_const).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_le.mpr (single_bounds T (rule ω) g))




theorem risk_bounds {T : Nat} {m : Mode} {f : Risk} (h : f ∈ risks m T) (g : Game) :
    -(T:ℝ) ≤ f g ∧ f g ≤ T := by
  obtain ⟨Ω,ms,μ,prob,r,hr,_,eq⟩ := h
  rw [eq]
  have z := single_int μ T r hr g
  constructor
  · simpa using integral_mono (integrable_const (-(T:ℝ))) z
      (fun ω ↦ (single_bounds T (r ω) g).1)
  · simpa using integral_mono z (integrable_const (T:ℝ))
      (fun ω ↦ (single_bounds T (r ω) g).2)

theorem below_worst {T : Nat} {m : Mode} {f : Risk} (h : f ∈ risks m T) (g : Game) :
    f g ≤ worst f :=
  le_ciSup (show BddAbove (Set.range f) from ⟨(T:ℝ),by
    rintro _ ⟨x,rfl⟩; exact (risk_bounds h x).2⟩) g

theorem below_value {T : Nat} {m : Mode} {a : ℝ}
    (ne : (risks m T).Nonempty) (h : ∀ f ∈ risks m T, a ≤ worst f) :
    a ≤ value m T := by
  apply le_csInf (ne.image worst)
  rintro _ ⟨f,hf,rfl⟩
  exact h f hf

theorem value_le {T : Nat} {m : Mode} {f : Risk} (h : f ∈ risks m T) : value m T ≤ worst f := by
  have x : X := ⟨(start,1),le_rfl,by decide,by decide⟩
  apply csInf_le _ (Set.mem_image_of_mem _ h)
  refine ⟨-(T:ℝ),?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact (risk_bounds hg (fun _ ↦ x,fun _ ↦ false)).1.trans (below_worst hg _)

theorem order {T : Nat} {m u : Mode}
    (inc : ∀ π, Allows u π → Allows m π) (ne : (risks u T).Nonempty) :
    value m T ≤ value u T := by
  apply below_value ne
  rintro f ⟨Ω,ms,μ,prob,r,hr,h,e⟩
  exact value_le (m := m) ⟨Ω,ms,μ,prob,r,hr,fun ω ↦ inc _ (h ω),e⟩

theorem online_list (π) (h : Allows .online π) : Allows .list π := by
  obtain ⟨a,e⟩ := h
  exact ⟨toList a,e⟩

end C12.Regret
