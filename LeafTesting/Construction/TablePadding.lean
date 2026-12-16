import LeafTesting.Construction.PaperClass

namespace C12.Dim

/-- The paper only constrains one-based indices in blocks starting at t. -/
def ValidNoRect (t : Nat) (A : Table) : Prop :=
  ∀ b, t ≤ b → ∀ rs cs : List Nat,
    rs.Nodup → rs.length = 32 → cs.Nodup → cs.length = 16 →
    (∀ i ∈ rs, 1 ≤ i ∧ i ≤ b^5) → (∀ j ∈ cs, 1 ≤ j ∧ j ≤ b^3) →
    (∀ i ∈ rs, ∀ j ∈ cs, A b i j = true) → False

def padding (t : Nat) (A : Table) : Table := fun b i j ↦
  if t ≤ b ∧ 1 ≤ i ∧ i ≤ b^5 ∧ 1 ≤ j ∧ j ≤ b^3 then A b i j else false

theorem padding_eq {t b i j : Nat} (A : Table) (hb : t ≤ b)
    (hi : 1 ≤ i ∧ i ≤ b^5) (hj : 1 ≤ j ∧ j ≤ b^3) :
    padding t A b i j = A b i j :=
  ite_eq_left ⟨hb, hi.1, hi.2, hj⟩

theorem padding_true {t b i j : Nat} {A : Table} (e : padding t A b i j = true) :
    t ≤ b ∧ (1 ≤ i ∧ i ≤ b^5) ∧ (1 ≤ j ∧ j ≤ b^3) ∧ A b i j = true := by
  unfold padding at e
  split at e
  · rename_i h
    exact ⟨h.1, ⟨h.2.1,h.2.2.1⟩, h.2.2.2, e⟩
  · contradiction

theorem padding_noRect {t : Nat} {A : Table} (nr : ValidNoRect t A) : NoRect (padding t A) := by
  intro b rs cs dr lr dc lc all
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil rs (by intro h; simp [h] at lr)
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil cs (by intro h; simp [h] at lc)
  exact nr b (padding_true (all i hi j hj)).1 rs cs dr lr dc lc
    (fun r hr ↦ (padding_true (all r hr j hj)).2.1)
    (fun c hc ↦ (padding_true (all i hi c hc)).2.2.1)
    (fun r hr c hc ↦ (padding_true (all r hr c hc)).2.2.2)

theorem padding_dimension {t : Nat} {A : Table} (nr : ValidNoRect t A)
    (support : ∃ b i j, t ≤ b ∧ (1 ≤ i ∧ i ≤ b^5) ∧ (1 ≤ j ∧ j ≤ b^3) ∧ A b i j = true) :
    ∃ d, 1 ≤ d ∧ d ≤ 20 ∧ HasDim (family t (padding t A)) (valid t) d := by
  obtain ⟨b,i,j,hb,hi,hj,e⟩ := support
  exact paper_dimension t _ (padding_noRect nr)
    ⟨some (b,i),(b,j),⟨hb,hi⟩,⟨hb,hj⟩,by simp [block, padding_eq A hb hi hj, e]⟩

theorem padding_family_eq {t : Nat} (A : Table) (r : Index) (hr : valid t r)
    (x : Subtype (domain t)) : family t (padding t A) r x = family t A r x := by
  obtain ⟨⟨c,j⟩,hx⟩ := x
  cases r with
  | none => rfl
  | some r =>
    obtain ⟨b,i⟩ := r
    by_cases h : b = c
    · subst c
      simp [family, block, padding_eq A hr.1 hr.2 hx.2]
    · simp [family, block, h]

end C12.Dim
