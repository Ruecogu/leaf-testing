import LeafTesting.Dimension.Shattering

namespace C12.Dim

/-- Selecting one witness per leaf yields a duplicate-free list of admissible indices. -/
theorem leaves {X I : Type} (h : I → X → Bool) (d : Nat) (H : I → Prop) (s : Shat h d H) :
    ∃ l : List I, l.Nodup ∧ l.length = 2^d ∧ ∀ i ∈ l, H i := by
  induction d generalizing H with
  | zero =>
    obtain ⟨i, hi⟩ := s
    exact ⟨[i], by simp, rfl, by simpa using hi⟩
  | succ d ih =>
    obtain ⟨x, left, right⟩ := s
    obtain ⟨a, da, la, ha⟩ := ih _ left
    obtain ⟨b, db, lb, hb⟩ := ih _ right
    refine ⟨a ++ b, List.nodup_append.mpr ⟨da, db, ?_⟩, ?_, ?_⟩
    · intro i hi j hj eq
      subst j
      exact Bool.false_ne_true ((ha i hi).2.symm.trans (hb i hj).2)
    · rw [List.length_append, la, lb, Nat.pow_succ, Nat.mul_two]
    · intro i hi
      exact (List.mem_append.mp hi).elim (fun e ↦ (ha i e).1) (fun e ↦ (hb i e).1)

end C12.Dim
