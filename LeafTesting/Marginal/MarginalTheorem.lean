import LeafTesting.UpperBound.BestAdvice
import LeafTesting.LowerBound.SideMean
import LeafTesting.Marginal.ScaleLimit
import LeafTesting.UpperBound.GridIntegral
import LeafTesting.Marginal.BlockLower
namespace C12.Marginal
open C12.Matrix MeasureTheory C12.Dual Sampling Filter
noncomputable section
abbrev Coins := Trial (List Nat) Unit
def coins (T : Nat) := mix (draws (List.range T) T) (Measure.dirac ())
def common (T d : Nat) : Learner Coins :=
  fun u xs => Dual.policy T (bestAdvice T d xs) u.sample

theorem legal (T d : Nat) (ht : 0 < T) (ν : Measure X) :
    D T ν (coins T) (common T d) ∈ achievable T ν := by
  have ne : draws (List.range T) T ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [draws_length,List.length_range]
    exact Nat.pow_pos ht
  refine ⟨Coins,inferInstance,coins T,mix_prob _ ne _,common T d,?_,rfl⟩
  intro l h r hr c s
  exact (Set.to_countable _).measurableSet

theorem common_bound (ν : Measure X) [IsProbabilityMeasure ν] (d : Nat)
    (hd : Dim.HasDim predict (fun _ => True) d) (T : Nat) (ht : 0 < T)
    (F : Finset X) (g : Bool → ℝ) (hg : ∀ u, 0 < g u) (gu : ∀ u, g u < 1)
    (h : H) :
    D T ν (coins T) (common T d) h ≤ overhead T d F g +
      T*(2*g false + 1/(T:ℝ) + 2*g true*ν.real ((F:Set X)ᶜ)) + 1 := by
  let P := Measure.pi (fun _ : Fin T => ν)
  let x := fun s : Fin T → X => Elim.extendInput s
  let a := fun s => bestAdvice T d ((List.range T).map (x s))
  let f := fun s l => Elim.excess (List.range T) (Dual.policy T (a s) l) (predict h ∘ x s)
  obtain ⟨i,eq⟩ := grid_integral T ht P f (fun s l => Star.excess_bounds T _ _)
  obtain ⟨j,bd⟩ := side_mean T F g hg ν
  have jf : Integrable (fun s => fee T F g (x s)) P := j
  let c := overhead T d F g
  have cf : Integrable (fun s => c + fee T F g (x s)) P := (integrable_const c).add jf
  refine eq.trans_le ((integral_mono i (cf.add (integrable_const (1:ℝ)))
    (fun s => best_bound T d ht hd F g hg gu (x s) h)).trans ?_)
  rw [integral_add' cf (integrable_const _)]
  change (∫ s, c + fee T F g (x s) ∂P) + _ ≤ _
  rw [integral_add (integrable_const c) jf,integral_const,integral_const,probReal_univ,
    one_smul,one_smul]
  exact add_le_add (add_le_add le_rfl bd) le_rfl

theorem common_rate (d : Nat) (hd : 1 ≤ d) (hu : d ≤ 20)
    (dim : Dim.HasDim predict (fun _ => True) d)
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ h, D T ν (coins T) (common T d) h ≤ ε * scale T + 1 := by
  obtain ⟨F,tune⟩ := dual_tune ν d hd hu ε he
  filter_upwards [tune,eventually_gt_atTop 0] with T t ht h
  obtain ⟨g,hg,gu,b⟩ := t
  exact (common_bound ν d dim T ht F g hg gu h).trans (add_le_add b le_rfl)

theorem marginal_upper (ν : Measure X) [IsProbabilityMeasure ν] :
    Tendsto (fun T => V T ν / scale T) atTop (nhds 0) := by
  obtain ⟨d,hd,hu,dim⟩ := dimension
  apply scale_limit
  intro ε he
  filter_upwards [common_rate d hd hu dim ν ε he,eventually_gt_atTop 0] with T b ht
  exact ⟨(range_V T ν).1,value_upper (legal T d ht ν) b⟩

theorem prop_marginal :
    (∀ ν : Measure X, IsProbabilityMeasure ν →
      Tendsto (fun T => V T ν / scale T) atTop (nhds 0)) ∧
    ∀ r : Nat → ℝ, (∀ T, 0 < T → 0 < r T) →
      Tendsto (fun T => r T / scale T) atTop (nhds 0) →
      ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ∃ t : Nat → Nat, StrictMono t ∧
        Tendsto (fun j => V (t j) ν / r (t j)) atTop atTop :=
  ⟨fun ν _ => marginal_upper ν,marginal_lower⟩

theorem no_sqrt :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ∃ t : Nat → Nat, StrictMono t ∧
      Tendsto (fun j => V (t j) ν / Real.sqrt (t j)) atTop atTop :=
  marginal_lower (fun T => Real.sqrt T) (fun _ ht => by positivity) sqrt_scale_limit
end
end C12.Marginal
