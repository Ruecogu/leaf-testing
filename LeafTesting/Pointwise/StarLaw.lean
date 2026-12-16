import LeafTesting.Pointwise.StarMeas
import LeafTesting.Pointwise.TwoCoords
import LeafTesting.Probability.NoiseLift
import LeafTesting.Pointwise.Geometric
import LeafTesting.Pointwise.StarSupport
namespace C12.Star
open Protocol Adaptive C12.Matrix Probe MeasureTheory
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω]
def extIndex {T : Nat} (s : Fin T → Nat) (j : Nat) := if h : j < T then s ⟨j,h⟩ else 0
abbrev Space (T : Nat) (Ω : Type) := Trial Env ((Fin T → Nat) × Ω)
def joint (T : Nat) (μ : Measure Ω) := mix (noises (List.range T)) (trialLaw μ geom T)

theorem regular (T : Nat) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : (Fin T → Nat) → Ω → Policy)
    (hp : ∀ s, DecisionFibers (fun p ↦ MeasurableSet {ω | p ω}) (π s)) :
    Regular T (joint T μ) (experiment T extIndex π) (fun i => geom.real {i}) := by
  let P := trialLaw μ geom T
  let : IsProbabilityMeasure (joint T μ) := mix_prob _ (ne _) P
  obtain ⟨ip,ic,iz⟩ := experiment_integrable T extIndex π hp (joint T μ)
  refine ⟨ip,ic,iz,?_⟩
  intro i
  let y := fun (j : Nat) (w : Space T Ω) => if i = extIndex w.coin.1 j then (1:ℝ) else 0
  have cy (j : Nat) (h : j < T) : y j = fun w => coordHit i (⟨j,h⟩ : Fin T) w.coin := by
    funext w
    simp [y,extIndex,h,coordHit,eq_comm]
  have eq : count T (experiment T extIndex π) i = fun w => ∑ j ∈ Finset.range T, y j w := by
    funext w
    simp only [count,count_range,mark,experiment,decide_eq_true_eq,y]
  rw [eq]
  apply binary_moment (joint T μ) T y
  · intro j _ w
    unfold y
    split <;> simp
  · intro j h
    rw [cy j h]
    obtain ⟨hi,he⟩ := coord_mean μ geom T i ⟨j,h⟩
    obtain ⟨a,b⟩ := lift_mean T P _ hi
    exact ⟨a,b.trans he⟩
  · intro j h k g d
    rw [cy j h,cy k g]
    obtain ⟨hi,he⟩ := coord_pair μ geom T i ⟨j,h⟩ ⟨k,g⟩ (fun e => d (congrArg Fin.val e))
    obtain ⟨a,b⟩ := lift_mean T P _ hi
    exact ⟨a,b.trans he⟩
end
end C12.Star
