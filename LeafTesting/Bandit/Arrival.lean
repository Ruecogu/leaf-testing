import LeafTesting.Bandit.BanditLower
import LeafTesting.Protocol.OrderPolicy

namespace C12.Matrix
open Protocol OrderPolicy MeasureTheory Dim

def arrivalRule {Ω : Type} (a : Ω → Online X) : Learner Ω :=
  fun ω ↦ toPool (toList (a ω))

theorem arrival_admissible {Ω : Type} [MeasurableSpace Ω] (a : Ω → Online X)
    (ha : ∀ xs hist, Measurable (fun ω ↦ (a ω).choose xs hist)) :
    Admissible (arrivalRule a) := by
  intro xs hist rem ne c
  cases rem with
  | nil => exact False.elim (ne rfl)
  | cons p ps =>
    let B := {b : Bool | (⟨p, by simp⟩, b) = c}
    have hB : MeasurableSet B := (Set.to_countable B).measurableSet
    exact ha (xs.take (hist.length+1)) hist hB

noncomputable def arrivalDiff (T : Nat) (a : Online X) (h : H) (xy : Nat → X × Bool) :=
  let x := fun j ↦ (xy j).1
  let y := fun j ↦ (xy j).2
  trajectoryDiff (predict h ∘ x) y (playOnline a x y (List.range T))

theorem arrival_eq (T : Nat) {Ω : Type} (a : Ω → Online X) (h : H) (ω : Ω)
    (xy : Nat → X × Bool) :
    banditDiff T (arrivalRule a) h ω xy = arrivalDiff T (a ω) h xy := by
  unfold banditDiff arrivalDiff
  simp only [Adaptive.play,arrivalRule,list_to_pool_aux,online_to_list,playList]
  simp

theorem bandit_arrival :
    Countable X ∧ Countable H ∧
    (∃ d, 1 ≤ d ∧ d ≤ 20 ∧ HasDim predict (fun _ ↦ True) d) ∧
    ∃ T₀ : Nat, ∀ T ≥ T₀, ∃ ν : Measure X, IsProbabilityMeasure ν ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∃ (P : Measure (Trial Scenario Ω)) (data : H → Scenario → Nat → X × Bool),
        InitialLaw T ν μ P data ∧
        ∀ a : Ω → Online X, (∀ xs hist, Measurable (fun ω ↦ (a ω).choose xs hist)) →
          ∃ h : H, Integrable (fun z ↦ arrivalDiff T (a z.coin) h (data h z.sample)) P ∧
          (127:ℝ)/32768 * Real.sqrt ((T:ℝ) * (⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) ≤
            ∫ z, arrivalDiff T (a z.coin) h (data h z.sample) ∂P := by
  obtain ⟨xc,hc,d,t,main⟩ := bandit_pool
  refine ⟨xc,hc,d,t,?_⟩
  intro T ht
  obtain ⟨ν,pr,m⟩ := main T ht
  refine ⟨ν,pr,?_⟩
  intro Ω ms μ prob
  obtain ⟨P,data,law,b⟩ := m Ω μ
  refine ⟨P,data,law,?_⟩
  intro a ha
  simpa only [arrival_eq] using b (arrivalRule a) (arrival_admissible a ha)

/-- The four outcomes have equal weight. The sorted pair is a permutation of the input. -/
def fairPairs : List (Bool × Bool) :=
  [(false,false),(false,true),(true,false),(true,true)]

def sortedPair (p : Bool × Bool) : Bool × Bool := (p.1 && p.2, p.1 || p.2)

def casesOf (f : Bool × Bool → Bool) := (fairPairs.filter f).length

theorem sorting_dependence :
    fairPairs.length = 4 ∧
    (∀ a b : Bool, casesOf (fun p ↦ p.1 == a && p.2 == b) = 1) ∧
    (∀ a : Bool, casesOf (fun p ↦ p.1 == a) = 2 ∧ casesOf (fun p ↦ p.2 == a) = 2) ∧
    (∀ p : Bool × Bool, sortedPair p = p ∨ sortedPair p = p.swap) ∧
    casesOf (fun p ↦ (sortedPair p).1) = 1 ∧
    casesOf (fun p ↦ (sortedPair p).2) = 3 ∧
    casesOf (fun p ↦ (sortedPair p).1 && (sortedPair p).2) = 1 ∧
    fairPairs.length * casesOf (fun p ↦ (sortedPair p).1 && (sortedPair p).2) ≠
      casesOf (fun p ↦ (sortedPair p).1) * casesOf (fun p ↦ (sortedPair p).2) := by
  decide

end C12.Matrix
