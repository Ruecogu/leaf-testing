import LeafTesting.Bandit.DBandPath

namespace C12.Matrix.Ber
open Protocol MeasureTheory
noncomputable section

abbrev ArrivalCost := List X → Ledger → Bool

def arrivalPool (a : ArrivalCost) (l : List X) : CostPolicy
  | _,[],ne => False.elim (ne rfl)
  | h,j::_,_ => (⟨j,by simp⟩,a (l.take (h.length+1)) h)

def embedCost {Ω : Type} (a : Ω → ArrivalCost) : CostLearner Ω := fun ω ↦ arrivalPool (a ω)

theorem embed_cost_meas {Ω : Type} [MeasurableSpace Ω] {a : Ω → ArrivalCost}
    (ha : ∀ l h, Measurable (fun ω ↦ a ω l h)) : CostMeas (embedCost a) := by
  intro l h xs ne c
  cases xs with
  | nil => exact False.elim (ne rfl)
  | cons p ps =>
    let B := {b : Bool | (⟨p, by simp⟩, b) = c}
    have hB : MeasurableSet B := (Set.to_countable B).measurableSet
    exact ha (l.take (h.length+1)) h hB

/-- Input j is appended to the public prefix before selecting its action. -/
def paidStream (a : ArrivalCost) (xy : ℕ → X × Bool) : List X → Ledger → List ℕ → Ledger
  | _,_,[] => []
  | seen,h,j::js =>
    let l := seen ++ [(xy j).1]
    let b := a l h
    let u : Paid := ⟨j,b,chosenCost b (xy j).2⟩
    u :: paidStream a xy l (u::h) js

theorem stream_eq (a : ArrivalCost) (xy : ℕ → X × Bool) (seen : List X) (h : Ledger)
    (xs : List ℕ) (len : seen.length = h.length) :
    paidRun (arrivalPool a (seen ++ xs.map (fun j ↦ (xy j).1))) (fun j ↦ (xy j).2)
      xs.length h xs = paidStream a xy seen h xs := by
  induction xs generalizing seen h with
  | nil => rfl
  | cons j js ih =>
    let l := seen ++ [(xy j).1]
    let u : Paid := ⟨j,a l h,chosenCost (a l h) (xy j).2⟩
    have pfx : (seen ++ (xy j).1 :: js.map (fun j ↦ (xy j).1)).take (h.length+1) = l := by
      simpa only [l,List.append_assoc,List.cons_append,List.nil_append] using
        (show (l ++ js.map (fun j ↦ (xy j).1)).take (h.length+1) = l from by
          rw [show h.length+1 = l.length by simp [l,len],List.take_append_length])
    simp only [List.length_cons,List.map_cons,paidRun,List.cons_ne_nil,↓reduceDIte,
      arrivalPool,pfx,List.erase_cons_head,paidStream]
    have r := ih l (u::h) (by simp [l,len])
    simpa only [l,u,List.append_assoc,List.cons_append,List.nil_append] using
      congrArg (List.cons u) r

def streamDiff (T : ℕ) (a : ArrivalCost) (h : H) (xy : ℕ → X × Bool) : ℝ :=
  paidGap (fun j ↦ predict h (xy j).1) (fun j ↦ (xy j).2) (paidStream a xy [] [] (List.range T))

theorem stream_diff {Ω : Type} (T : ℕ) (a : Ω → ArrivalCost) (h : H) (ω : Ω)
    (xy : ℕ → X × Bool) : paidDiff T (embedCost a) h ω xy = streamDiff T (a ω) h xy := by
  unfold streamDiff
  rw [← stream_eq (a ω) xy [] [] (List.range T) rfl]
  rfl

def HasGap (h : H) : Prop :=
  ∀ x, meanCost (predict h x) (!(predict h x)) - meanCost (predict h x) (predict h x) =
    if predict h x then 1/2 else 1/4

theorem bandit_pool (T : ℕ) (ht : start ≤ T) :
    Witness T (tables T) ∧ IsProbabilityMeasure (muT T ht) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      InitialLaw T (muT T ht) μ (mix (scenarios T) μ) (initial ht) ∧
      ∀ A : CostLearner Ω, CostMeas A → ∃ h : H, HasGap h ∧
        Integrable (fun z : Trial Scenario Ω ↦ paidDiff T A h z.coin (initial ht h z.sample))
          (mix (scenarios T) μ) ∧
        (127:ℝ)/32768 * Real.sqrt ((T:ℝ) * (⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) ≤
          ∫ z, paidDiff T A h z.coin (initial ht h z.sample) ∂mix (scenarios T) μ := by
  obtain ⟨w,pr,m⟩ := at_start T ht
  refine ⟨w,pr,?_⟩
  intro Ω ms μ prob
  obtain ⟨law,b⟩ := m Ω μ
  refine ⟨law,?_⟩
  intro A ha
  obtain ⟨h,integ,lo⟩ := b (decodeRule A) (decode_meas ha)
  refine ⟨h,fun x ↦ fixed_gap _,?_⟩
  simp only [paid_half,integral_div]
  exact ⟨integ.div_const _,by linarith only [lo]⟩

theorem bandit_arrival (T : ℕ) (ht : start ≤ T) :
    Witness T (tables T) ∧ IsProbabilityMeasure (muT T ht) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      InitialLaw T (muT T ht) μ (mix (scenarios T) μ) (initial ht) ∧
      ∀ a : Ω → ArrivalCost, (∀ l h, Measurable (fun ω ↦ a ω l h)) → ∃ h : H, HasGap h ∧
        Integrable (fun z : Trial Scenario Ω ↦ streamDiff T (a z.coin) h (initial ht h z.sample))
          (mix (scenarios T) μ) ∧
        (127:ℝ)/32768 * Real.sqrt ((T:ℝ) * (⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) ≤
          ∫ z, streamDiff T (a z.coin) h (initial ht h z.sample) ∂mix (scenarios T) μ := by
  obtain ⟨w,pr,m⟩ := bandit_pool T ht
  refine ⟨w,pr,?_⟩
  intro Ω ms μ prob
  obtain ⟨law,b⟩ := m Ω μ
  refine ⟨law,?_⟩
  intro a ha
  simpa only [stream_diff] using b (embedCost a) (embed_cost_meas ha)

end
end C12.Matrix.Ber
