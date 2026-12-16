import LeafTesting.Dimension.DimensionDrop

namespace C12.Dim
variable {X I : Type} (h : I → X → Bool)

/-- A fixed expert has no access to a target or observed labels. -/
noncomputable def expertStep (H : I → Prop) (flip : Bool) (x : X) : Bool := by
  classical
  exact if ∃ i, H i then if flip then !(soa h H x) else soa h H x else false

noncomputable def expert : (I → Prop) → List Bool → List X → List Bool
  | _, _, [] => []
  | H, mask, x :: xs =>
    let y := expertStep h H (mask.headD false) x
    y :: expert (branch h H x y) mask.tail xs

theorem expert_replay (i : I) (xs : List X) {H : I → Prop} (hi : H i) :
    ∃ mask : List Bool, mask.length = xs.length ∧ mask.count true = soaMistakes h i H xs ∧
      expert h H mask xs = xs.map (h i) := by
  induction xs generalizing H with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨mask, size, count, replay⟩ := ih (H := branch h H x (h i x)) ⟨hi,rfl⟩
    let b := decide (soa h H x ≠ h i x)
    have step : expertStep h H b x = h i x := by
      have ne : ∃ j, H j := ⟨i,hi⟩
      simp only [expertStep, ne, ↓reduceIte, b]
      have bit : ∀ a b : Bool, (if decide (a ≠ b) then !a else a) = b := by decide
      exact bit _ _
    refine ⟨b :: mask, by simp [size], ?_, ?_⟩
    · rw [soaMistakes]
      by_cases he : soa h H x = h i x
      · simp [b, he, count]
      · simp [b, he, count, Nat.add_comm]
    · simp only [expert, List.headD_cons, List.tail_cons, step, replay, List.map_cons]

theorem expert_cover (i : I) (xs : List X) {H : I → Prop} {d : Nat}
    (bound : ¬ Shat h (d+1) H) (hi : H i) :
    ∃ mask : List Bool, mask.length = xs.length ∧ mask.count true ≤ d ∧
      expert h H mask xs = xs.map (h i) := by
  obtain ⟨m,l,c,e⟩ := expert_replay h i xs hi
  exact ⟨m,l,c.symm ▸ soa_mistakes_le h i xs bound hi,e⟩

end C12.Dim
