import Init
namespace C12.Dim
variable {X I : Type}
/-- H is the set of admissible indices. The two subtrees may query different inputs. -/
def Shat (h : I → X → Bool) : Nat → (I → Prop) → Prop
  | 0, H => ∃ i, H i
  | d+1, H => ∃ x, Shat h d (fun i ↦ H i ∧ h i x = false) ∧
                     Shat h d (fun i ↦ H i ∧ h i x = true)

theorem inhabited (h : I → X → Bool) (d : Nat) (H : I → Prop) (s : Shat h d H) :
    ∃ i, H i := by
  induction d generalizing H with
  | zero => exact s
  | succ d ih =>
    obtain ⟨_,a,_⟩ := s
    obtain ⟨i,hi,_⟩ := ih _ a
    exact ⟨i,hi⟩
end C12.Dim
