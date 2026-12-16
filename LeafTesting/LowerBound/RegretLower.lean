import LeafTesting.Protocol.Regret
import LeafTesting.LowerBound.FixedAverage
open MeasureTheory
noncomputable section
namespace C12.Regret
open C12.Matrix Empirical OrderPolicy

def lower (T : Nat) := (127:ℝ)/8192*Real.sqrt ((T:ℝ)*(⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ))

theorem fixed_risk (T : Nat) (ht : start ≤ T) (f : Risk) (hf : f ∈ risks .pool T) :
    lower T ≤ worst f := by
  obtain ⟨x,ys,ne,avg⟩ := fixed_average T ht
  obtain ⟨Ω,ms,μ,prob,rule,hr,allow,risk⟩ := hf
  obtain ⟨y,_,h⟩ := extract_mean μ ys ne (fun y ω ↦ single T (rule ω) (x,y))
    (fun y ↦ single_int μ T rule hr (x,y)) (lower T)
    (fun ω ↦ avg (rule ω ((List.range T).map x)))
  have mem : f ∈ risks .pool T := ⟨Ω,ms,μ,prob,rule,hr,allow,risk⟩
  apply le_trans _ (below_worst mem (x,y))
  rwa [risk]

theorem transfer {m u : Mode} {T : Nat} (inc : ∀ π, Allows u π → Allows m π)
    (ne : (risks u T).Nonempty) : (risks m T).Nonempty := by
  obtain ⟨f,Ω,ms,μ,prob,rule,hr,allow,e⟩ := ne
  exact ⟨f,Ω,ms,μ,prob,rule,hr,fun ω ↦ inc _ (allow ω),e⟩

theorem lower_chain (T : Nat) (ht : start ≤ T) (a : ℝ)
    (upper : ∃ f ∈ risks .online T, ∀ g, f g ≤ a) :
    lower T ≤ value .pool T ∧ value .pool T ≤ value .list T ∧
      value .list T ≤ value .online T ∧ value .online T ≤ a := by
  obtain ⟨f,hf,b⟩ := upper
  have ne : (risks .online T).Nonempty := ⟨f,hf⟩
  have nl := transfer online_list ne
  have inc : ∀ π, Allows .list π → Allows .pool π := fun _ _ ↦ True.intro
  have np := transfer inc nl
  let x : X := ⟨(start,1),le_rfl,by decide,by decide⟩
  let _ : Nonempty Game := ⟨fun _ ↦ x,fun _ ↦ false⟩
  exact ⟨below_value np (fixed_risk T ht),order inc nl,order online_list ne,
    (value_le hf).trans (ciSup_le b)⟩

end C12.Regret
