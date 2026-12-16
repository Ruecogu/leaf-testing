import LeafTesting.Probability.Scenarios
import LeafTesting.Probability.MixIntegral
import LeafTesting.Probability.MixProb

open MeasureTheory
noncomputable section
namespace C12.Matrix
open Sampling Adaptive Protocol Empirical

variable {Ω : Type} [MeasurableSpace Ω]

abbrev Learner (Ω : Type) := Ω → List X → Policy

def Admissible (rule : Learner Ω) : Prop :=
  ∀ xs, DecisionFibers (fun p ↦ MeasurableSet {ω | p ω}) (fun ω ↦ rule ω xs)

def publicList {T : Nat} (ht : start ≤ T) (l : List Nat) :=
  (List.range T).map (fun j ↦ point ht (atPos l j))

def initial {T : Nat} (ht : start ≤ T) (h : H) (s : Scenario) (j : Nat) : X × Bool :=
  pairAt ht h (atPos s.1 j) (s.2 j)

def lossDiff (T : Nat) (rule : Learner Ω) (h : H) (ω : Ω) (xy : Nat → X × Bool) : ℝ :=
  let xs := List.range T
  let x := fun j ↦ (xy j).1
  let y := fun j ↦ (xy j).2
  (fixedLoss xs (rule ω (xs.map x)) y : ℝ) - errors xs (predict h ∘ x) y

def payoff {T : Nat} (ht : start ≤ T) (rule : Learner Ω) (h : H) (z : Trial Scenario Ω) :=
  lossDiff T rule h z.coin (initial ht h z.sample)

def onColumns {T : Nat} (ht : start ≤ T) (rule : Learner Ω) (ω : Ω) (l : List Nat) :=
  rule ω (publicList ht l)

omit [MeasurableSpace Ω] in
theorem payoff_eq {T : Nat} (ht : start ≤ T) (rule : Learner Ω) (i : Nat)
    (s : Scenario) (ω : Ω) :
    payoff ht rule (target ht i) ⟨s,ω⟩ =
      (cost T ht (onColumns ht rule ω) i s.1 s.2 : ℝ) - bench T ht i s.1 s.2 := by
  let r := marks ht i ∘ atPos s.1
  change (fixedLoss (List.range T) (onColumns ht rule ω s.1) (labels r s.2) : ℝ) -
    (Trace.comparator r s.2 (List.range T) : ℝ) = _
  rw [fixedLoss_eq]
  rfl

theorem valid_length (T : Nat) (ht : start ≤ T) : scenarios T ≠ [] := by
  have h : 0 < T := lt_of_lt_of_le (by decide : 0 < start) ht
  apply List.ne_nil_of_length_pos
  have hp : 0 < ((scenarios T).length : ℝ) := by rw [scen_length, volume]; positivity
  exact_mod_cast hp

omit [MeasurableSpace Ω] in
theorem avg_payoff {T : Nat} (ht : start ≤ T) (rule : Learner Ω) (i : Nat) (ω : Ω) :
    rs (scenarios T) (fun s ↦ payoff ht rule (target ht i) ⟨s,ω⟩) /
      ((scenarios T).length:ℝ) = gap T ht (onColumns ht rule ω) i := by
  have e := rs_diff (scenarios T) (fun s ↦ cost T ht (onColumns ht rule ω) i s.1 s.2)
    (fun s ↦ bench T ht i s.1 s.2) 1
  simp only [div_one,scen_total] at e
  simp only [payoff_eq,e,scen_length,gap]

theorem joint_lower (T : Nat) (ht : start ≤ T) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (rule : Learner Ω) (hr : Admissible rule) :
    ∃ h : H, Integrable (payoff ht rule h) (mix (scenarios T) μ) ∧
      rate T ≤ ∫ z, payoff ht rule h z ∂mix (scenarios T) μ := by
  have legal : LegalRandom (onColumns ht rule) := fun l ↦ hr (publicList ht l)
  obtain ⟨i,_,a⟩ := coin_lower μ T ht (onColumns ht rule) legal
  have m : Measurable (payoff ht rule (target ht i)) := by
    apply of_sections
    intro s
    simp only [payoff_eq]
    exact (cost_measurable T ht _ legal i s.1 s.2).sub measurable_const
  have int (s : Scenario) : Integrable (fun ω ↦ payoff ht rule (target ht i) ⟨s,ω⟩) μ := by
    simp only [payoff_eq]
    exact (cost_integrable μ T ht _ legal i s.1 s.2).sub (integrable_const _)
  obtain ⟨hi,eq⟩ := mix_integral (scenarios T) (valid_length T ht) μ _ m int
  refine ⟨target ht i,hi,?_⟩
  rw [eq]
  simpa only [avg_payoff] using a

end C12.Matrix
