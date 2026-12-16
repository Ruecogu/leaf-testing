import LeafTesting.LowerBound.BernoulliStatement
import LeafTesting.Marginal.MarginalValue
namespace C12.Matrix.Ber
open MeasureTheory Filter Marginal Protocol
noncomputable section
instance berNonempty : Nonempty H := ⟨⟨Dim.family start tables none,none,True.intro,rfl⟩⟩
local instance countX : Countable X := thm_pool.1
variable {Ω : Type} [MeasurableSpace Ω]
def D (T : Nat) (ν : Measure X) (μ : Measure Ω) (A : Learner Ω) (h : H) :=
  ∫ w, Elim.excess (List.range T) (act T A w.1 w.2) (predict h ∘ Elim.extendInput w.1)
    ∂(Measure.pi (fun _ : Fin T => ν)).prod μ

def achievable (T : Nat) (ν : Measure X) : Set (H → ℝ) :=
  {f | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Learner Ω), Admissible A ∧ f = D T ν μ A}

def worst (f : H → ℝ) := ⨆ h, f h
def V (T : Nat) (ν : Measure X) := sInf (worst '' achievable T ν)

theorem inhabited (T : Nat) (ν : Measure X) : (achievable T ν).Nonempty := by
  let A : Learner Unit := fun _ _ => Elim.policy []
  refine ⟨_,Unit,inferInstance,Measure.dirac (),inferInstance,A,?_,rfl⟩
  intro l h r ne c
  exact (Set.to_countable _).measurableSet

variable {T : Nat} {ν : Measure X} [IsProbabilityMeasure ν]

theorem bounds {f} (hf : f ∈ achievable T ν) (h : H) : 0 ≤ f h ∧ f h ≤ T := by
  obtain ⟨Ω,ms,μ,pr,A,ha,rfl⟩ := hf
  have i := Star.excess_int T (act T A) (fun s => ha _)
    ((Measure.pi (fun _ : Fin T => ν)).prod μ) (fun s => predict h ∘ Elim.extendInput s)
  unfold D
  refine ⟨integral_nonneg (fun w => (Star.excess_bounds _ _ _).1),?_⟩
  simpa using integral_mono i (integrable_const (T:ℝ)) (fun w => (Star.excess_bounds _ _ _).2)

theorem below {f} (hf : f ∈ achievable T ν) (h : H) : f h ≤ worst f :=
  le_ciSup (show BddAbove (Set.range f) from ⟨(T:ℝ),by
    rintro _ ⟨j,rfl⟩; exact (bounds hf j).2⟩) h

theorem value_lower {a : ℝ} (ha : ∀ f ∈ achievable T ν, ∃ h, a ≤ f h) : a ≤ V T ν := by
  apply le_csInf ((inhabited T ν).image worst)
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨h,b⟩ := ha f hf
  exact b.trans (below hf h)

theorem value_upper {a : ℝ} {f} (hf : f ∈ achievable T ν) (ha : ∀ h, f h ≤ a) : V T ν ≤ a := by
  refine le_trans (csInf_le ?_ (Set.mem_image_of_mem worst hf)) (ciSup_le ha)
  refine ⟨0,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  let h := Classical.arbitrary H
  exact (bounds hg h).1.trans (below hg h)

theorem range_V (T : Nat) (ν : Measure X) [IsProbabilityMeasure ν] : 0 ≤ V T ν ∧ V T ν ≤ T := by
  obtain ⟨f,hf⟩ := inhabited T ν
  exact ⟨value_lower (fun _ hg => ⟨Classical.arbitrary H,(bounds hg _).1⟩),
    value_upper hf (fun h => (bounds hf h).2)⟩

def BlockBound : Prop :=
  ∀ N T : Nat, ∀ h : start ≤ N, ∀ j ≥ 1, ∀ ρ : Measure X, IsProbabilityMeasure ρ →
    ρ {x : X | x.val.1 = N} = 0 → T = 2^j*N →
    127/16384 * block N ≤ V T (Star.weight (j-1) • muT N h + (1-Star.weight (j-1)) • ρ)

theorem subsequence (bb : BlockBound) (r : ℕ → ℝ) (hr : ∀ T : ℕ, 0 < T → 0 < r T)
    (little : Tendsto (fun T ↦ r T / scale T) atTop (nhds 0)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∃ t : Nat → Nat, StrictMono t ∧
      Tendsto (fun j => V (t j) μ / r (t j)) atTop atTop := by
  obtain ⟨N,inc,large,ti,_,res⟩ := marginal_scale start r hr little
  have hn (j) := (le_max_right _ _).trans (large j)
  obtain ⟨μ,p,split⟩ := block_mix N inc hn
  refine ⟨μ,p,_,ti,res (fun T => V T μ) ?_⟩
  intro j hj
  obtain ⟨ρ,hρ,off,e,_⟩ := split j hj
  rw [e]
  exact bb _ _ (hn j) j hj ρ hρ off rfl

end
end C12.Matrix.Ber
