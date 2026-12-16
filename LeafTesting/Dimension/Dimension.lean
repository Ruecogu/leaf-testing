import LeafTesting.Dimension.BlockClass
import LeafTesting.Dimension.LeafCount
import LeafTesting.Dimension.OnePath

namespace C12.Dim

theorem depth_down {X I : Type} (h : I → X → Bool) (d m : Nat) (H : I → Prop)
    (s : Shat h (d+m) H) : Shat h d H := by
  obtain ⟨_,_,_,q⟩ := ones h m d H s
  exact shat_widen h d _ _ q (fun _ hi ↦ hi.1)

theorem dimension_bound (A : Table) (nr : NoRect A) (H : Index → Prop)
    (d : Nat) (s : Shat (block A) d H) : d ≤ 20 := by
  apply Nat.le_of_not_gt
  intro gt
  have e : d = 21 + (d-21) := by omega
  have t := depth_down (block A) 21 (d-21) H (by rwa [← e])
  obtain ⟨xs,nx,lx,sub⟩ := ones (block A) 16 5 H t
  obtain ⟨is,ni,li,all⟩ := leaves (block A) 5 _ sub
  exact lift_noRect A nr is xs ni li nx lx (fun i hi ↦ (all i hi).2)

def HasDim {X I : Type} (h : I → X → Bool) (H : I → Prop) (d : Nat) :=
  Shat h d H ∧ ∀ m, Shat h m H → m ≤ d

theorem bounded_max (P : Nat → Prop) (b : Nat) (one : P 1)
    (bound : ∀ m, P m → m ≤ b) : ∃ d, 1 ≤ d ∧ d ≤ b ∧ P d ∧ ∀ m, P m → m ≤ d := by
  induction b with
  | zero => have := bound 1 one; omega
  | succ b ih =>
    by_cases p : P (b+1)
    · exact ⟨_, by omega, Nat.le_refl _, p, bound⟩
    · obtain ⟨d,l,u,h,q⟩ := ih (fun m hm ↦ by
        have := bound m hm
        have : m ≠ b+1 := fun e ↦ p (e ▸ hm)
        omega)
      exact ⟨d,l,by omega,h,q⟩

theorem block_dimension (A : Table) (nr : NoRect A) (H : Index → Prop)
    (zero : H none) (nonempty : ∃ i x, H i ∧ block A i x = true) :
    ∃ d, 1 ≤ d ∧ d ≤ 20 ∧ HasDim (block A) H d := by
  obtain ⟨i,x,hi,hx⟩ := nonempty
  exact bounded_max (fun m ↦ Shat (block A) m H) 20
    ⟨x, ⟨none,zero,rfl⟩, ⟨i,hi,hx⟩⟩ (dimension_bound A nr H)
end C12.Dim
