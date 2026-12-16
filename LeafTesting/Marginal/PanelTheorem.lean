import LeafTesting.Marginal.PanelProtocol
import LeafTesting.UpperBound.SeedNoise
import LeafTesting.UpperBound.SeedRisk
import LeafTesting.Marginal.PanelLimit
namespace C12.Panels
open C12.Matrix Marginal MeasureTheory Filter
noncomputable section
variable {T d : ℕ}
local instance seedSpace (P : Lottery T) : MeasurableSpace P.A := ⊤
local instance seedSingleton (P : Lottery T) : MeasurableSingletonClass P.A := ⟨fun _ => trivial⟩

def performance (P : Lottery T) (ν : Measure X) := D T ν P.law.measure (rule P)

theorem admissible (P : Lottery T) : Admissible (rule P) := by
  intro xs hist rem h c
  exact trivial

theorem achieved (P : Lottery T) (ν : Measure X) : performance P ν ∈ achievable T ν :=
  ⟨P.A,inferInstance,P.law.measure,P.law.measure_prob,rule P,admissible P,rfl⟩

theorem panel_bound (P : Lottery T) (hp : Guarantee d P) (ν : Measure X) [IsProbabilityMeasure ν]
    (ht : 0 < T) (h : H) :
    performance P ν h ≤ ∫ s, envelope d T s ∂Measure.pi (fun _ : Fin T => ν) := by
  apply seed_risk P.law T d ht (rule P) ν h
  intro s
  apply seed_noise
  intro y
  have eq : (fun j : Fin T => Elim.extendInput s j) = s := by
    funext i
    simp [Elim.extendInput]
  have b := by_label P hp (Elim.extendInput s) y h
  rw [eq] at b
  exact b.trans (add_le_add le_rfl (paper_le d T s))

theorem exact_marginal :
    ∃ (d : ℕ) (G : ∀ T, Lottery T), 1 ≤ d ∧ d ≤ 20 ∧
      Dim.HasDim predict (fun _ => True) d ∧
      (∀ T, Admissible (rule (G T)) ∧
        (∀ z, Regret.Allows .list (rule (G T) z)) ∧
        (∀ (x : ℕ → X) (y : ℕ → Bool),
          (∫ z, Regret.single T (rule (G T) z) (x,y) ∂(G T).law.measure) ≤
            paperEnvelope d T (fun i => x i))) ∧
      ∀ ν : Measure X, IsProbabilityMeasure ν →
        (∀ T, performance (G T) ν ∈ achievable T ν) ∧
        Tendsto (fun T => worst (performance (G T) ν) / scale T) atTop (nhds 0) ∧
        Tendsto (fun T => V T ν / scale T) atTop (nhds 0) := by
  obtain ⟨d,dp,du,hd⟩ := dimension
  let G := fun T => Classical.choose (public_draw T d hd dp)
  have ok (T) : Guarantee d (G T) := Classical.choose_spec (public_draw T d hd dp)
  refine ⟨d,G,dp,du,hd,fun T => ⟨admissible _,?_,empirical_bound _ (ok T)⟩,?_⟩
  · intro z
    exact ⟨policyOf (fun xs => (G T).tree z (decode T xs)),rfl⟩
  intro ν pr
  exact ⟨fun T => achieved _ ν,panel_limit ν d (fun T => performance (G T) ν)
    (fun T _ => achieved _ ν) (fun T ht => panel_bound _ (ok T) ν ht)⟩
end
end C12.Panels
