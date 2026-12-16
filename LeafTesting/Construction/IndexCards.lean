import LeafTesting.Construction.TableTrials

namespace C12.Original
open C12.Matrix

def toFin (D : ℕ) (s : List ℕ) := Finset.univ.filter (fun j : Fin D => j.val+1 ∈ s)

theorem toFin_card {D : ℕ} {s : List ℕ} (nd : s.Nodup) (sub : s ⊆ indices D) :
    (toFin D s).card = s.length := by
  let f : Fin D → ℕ := fun j => j.val + 1
  have inj : Function.Injective f := fun _ _ h => Fin.ext (Nat.succ.inj h)
  have e : (toFin D s).image f = s.toFinset := by
    ext i
    rw [Finset.mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (Finset.mem_filter.mp hj).2
    · intro hi
      obtain ⟨lo,up⟩ := (mem_indices i D).mp (sub hi)
      let j : Fin D := ⟨i-1,by omega⟩
      have h : f j = i := Nat.sub_add_cancel lo
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,show f j ∈ s by rwa [h]⟩,h⟩
  rw [← Finset.card_image_of_injective _ inj,e,List.toFinset_card_of_nodup nd]

theorem toFin_indices (D : ℕ) : toFin D (indices D) = Finset.univ := by
  ext j
  simp [toFin,mem_indices]

theorem hit_card {D : ℕ} {s : List ℕ} (nd : s.Nodup) (sub : s ⊆ indices D)
    (r : ℕ → Bool) (b : Fin D → Bool) (eq : ∀ j : Fin D, r (j.val+1) = b j) :
    hits r s = ((toFin D s).filter (fun j => b j = true)).card := by
  have sub' : s.filter r ⊆ indices D := fun _ h => sub (List.mem_filter.mp h).1
  rw [hits,← toFin_card (nd.filter r) sub']
  congr 1
  ext j
  simp [toFin,eq]

end C12.Original
