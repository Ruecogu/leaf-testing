import LeafTesting.Dimension.Shattering
namespace C12.Dim
variable {X I : Type}

theorem shat_widen (h : I → X → Bool) (d : Nat) (H K : I → Prop)
    (s : Shat h d H) (sub : ∀ i, H i → K i) : Shat h d K := by
  induction d generalizing H K with
  | zero =>
    obtain ⟨i,hi⟩ := s
    exact ⟨i, sub i hi⟩
  | succ d ih =>
    obtain ⟨x,a,b⟩ := s
    exact ⟨x, ih _ _ a (fun i hi ↦ ⟨sub i hi.1, hi.2⟩),
      ih _ _ b (fun i hi ↦ ⟨sub i hi.1, hi.2⟩)⟩

/-- Each queried input along the positive path has a negative witness in the
    initial class. This excludes any earlier query from the remaining path. -/
theorem ones_with_witness (h : I → X → Bool) (m d : Nat) (H : I → Prop)
    (s : Shat h (d+m) H) :
    ∃ l : List X, l.Nodup ∧ l.length = m ∧
      Shat h d (fun i ↦ H i ∧ ∀ x ∈ l, h i x = true) ∧
      ∀ x ∈ l, ∃ i, H i ∧ h i x = false := by
  induction m generalizing H with
  | zero =>
    exact ⟨[], by simp, rfl, shat_widen h d H _ s (fun i hi ↦ ⟨hi, by simp⟩), by simp⟩
  | succ m ih =>
    obtain ⟨x,a,b⟩ := s
    obtain ⟨l,nd,len,tail,w⟩ := ih _ b
    have fresh : x ∉ l := by
      intro mem
      obtain ⟨i,⟨_,yes⟩,no⟩ := w x mem
      exact Bool.noConfusion (yes.symm.trans no)
    refine ⟨x::l, List.nodup_cons.mpr ⟨fresh, nd⟩, by simp [len], ?_, ?_⟩
    · apply shat_widen h d _ _ tail
      intro i hi
      exact ⟨hi.1.1, by simpa only [List.forall_mem_cons] using And.intro hi.1.2 hi.2⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact inhabited h (d+m) _ a
      · obtain ⟨i,hi,neg⟩ := w y hy
        exact ⟨i, hi.1, neg⟩

theorem ones (h : I → X → Bool) (m d : Nat) (H : I → Prop) (s : Shat h (d+m) H) :
    ∃ l : List X, l.Nodup ∧ l.length = m ∧ Shat h d (fun i ↦ H i ∧ ∀ x ∈ l, h i x = true) :=
  let ⟨l,nd,len,tail,_⟩ := ones_with_witness h m d H s
  ⟨l,nd,len,tail⟩

end C12.Dim
