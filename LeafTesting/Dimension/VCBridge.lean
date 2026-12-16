import LeafTesting.Construction.SelectedClass

namespace C12.Dim
variable {X I : Type}

def VCShat (h : I → X → Bool) (H : I → Prop) (xs : List X) :=
  xs.Nodup ∧ ∀ y : X → Bool, ∃ i, H i ∧ ∀ x ∈ xs, h i x = y x

def HasVC (h : I → X → Bool) (H : I → Prop) (v : Nat) :=
  (∃ xs, VCShat h H xs ∧ xs.length = v) ∧ ∀ xs, VCShat h H xs → xs.length ≤ v

theorem vc_tree (h : I → X → Bool) (H : I → Prop) (xs : List X)
    (s : VCShat h H xs) : Shat h xs.length H := by
  classical
  induction xs generalizing H with
  | nil =>
    obtain ⟨i,hi,_⟩ := s.2 (fun _ ↦ false)
    exact ⟨i,hi⟩
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp s.1
    have branch (b : Bool) : Shat h xs.length (fun i ↦ H i ∧ h i x = b) := by
      apply ih
      refine ⟨nd, ?_⟩
      intro y
      obtain ⟨i,hi,eq⟩ := s.2 (fun z ↦ if z = x then b else y z)
      refine ⟨i,⟨hi,by simpa using eq x (by simp)⟩,?_⟩
      intro z hz
      have ne : z ≠ x := by intro e; exact fresh (e ▸ hz)
      simpa [ne] using eq z (List.mem_cons_of_mem _ hz)
    exact ⟨x,branch false,branch true⟩

theorem vc_bounds (h : I → X → Bool) (H : I → Prop) (d : Nat)
    (pos : 1 ≤ d) (dim : HasDim h H d) :
    ∃ v, 1 ≤ v ∧ v ≤ d ∧ HasVC h H v := by
  let P := fun m ↦ ∃ xs, VCShat h H xs ∧ xs.length = m
  have one : P 1 := by
    have q := depth_down h 1 (d-1) H (by rw [show 1+(d-1)=d by omega]; exact dim.1)
    obtain ⟨x,⟨i,hi,a⟩,⟨j,hj,b⟩⟩ := q
    refine ⟨[x],⟨by simp,?_⟩,rfl⟩
    intro y
    cases e : y x with
    | false => exact ⟨i,hi,by simp [e,a]⟩
    | true => exact ⟨j,hj,by simp [e,b]⟩
  have upper : ∀ m, P m → m ≤ d := by
    rintro _ ⟨xs,s,rfl⟩
    exact dim.2 _ (vc_tree h H xs s)
  obtain ⟨v,l,u,a,b⟩ := bounded_max P d one upper
  exact ⟨v,l,u,a,fun xs s ↦ b _ ⟨xs,s,rfl⟩⟩

end C12.Dim

namespace C12.Matrix
open Dim

theorem vc_dimension : ∃ d v, 1 ≤ v ∧ v ≤ d ∧ d ≤ 20 ∧
    HasDim predict (fun _ ↦ True) d ∧ HasVC predict (fun _ ↦ True) v := by
  obtain ⟨d,l,u,q⟩ := dimension
  obtain ⟨v,a,b,c⟩ := vc_bounds predict _ d l q
  exact ⟨d,v,a,b,u,q,c⟩

end C12.Matrix
