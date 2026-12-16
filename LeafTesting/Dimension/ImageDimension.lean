import LeafTesting.Construction.TablePadding
namespace C12.Dim

theorem transport {X I J : Type} (f : I → X → Bool) (g : J → X → Bool)
    (m : Nat) (H : I → Prop) (K : J → Prop)
    (rep : ∀ i, H i → ∃ j, K j ∧ f i = g j) (s : Shat f m H) : Shat g m K := by
  induction m generalizing H K with
  | zero =>
    obtain ⟨i,hi⟩ := s
    obtain ⟨j,hj,_⟩ := rep i hi
    exact ⟨j,hj⟩
  | succ m ih =>
    obtain ⟨x,l,r⟩ := s
    refine ⟨x,ih _ _ ?_ l,ih _ _ ?_ r⟩ <;>
      intro i hi <;> obtain ⟨j,hj,e⟩ := rep i hi.1 <;>
      exact ⟨j,⟨hj,by rw [← e]; exact hi.2⟩,e⟩

abbrev evaluate (t : Nat) (A : Table) (f : imageClass t A) := f.val

instance (t : Nat) (A : Table) : Nonempty (imageClass t A) :=
  ⟨⟨family t A none,none,True.intro,rfl⟩⟩

theorem image_dimension {t : Nat} {A : Table} (nr : ValidNoRect t A)
    (support : ∃ b i j, t ≤ b ∧ (1 ≤ i ∧ i ≤ b^5) ∧ (1 ≤ j ∧ j ≤ b^3) ∧ A b i j = true) :
    ∃ d, 1 ≤ d ∧ d ≤ 20 ∧ HasDim (evaluate t A) (fun _ ↦ True) d := by
  obtain ⟨d,lo,up,s,maxi⟩ := padding_dimension nr support
  refine ⟨d,lo,up,transport _ _ d _ _ ?_ s,fun m h ↦ maxi m (transport _ _ m _ _ ?_ h)⟩
  · exact fun i hi ↦ ⟨⟨family t A i,i,hi,rfl⟩,True.intro,funext (padding_family_eq A i hi)⟩
  · intro f _
    obtain ⟨i,hi,e⟩ := f.property
    exact ⟨i,hi,e.symm.trans (funext (padding_family_eq A i hi)).symm⟩

end C12.Dim
