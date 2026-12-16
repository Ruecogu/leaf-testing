import LeafTesting.LowerBound.GoodHalf
import LeafTesting.LowerBound.PoolConstant
namespace C12.Sampling
open Params Adaptive Protocol Indexed Columns

def atPos (xs : List Nat) (j : Nat) := xs[j]?.getD 0

theorem rebuild (xs : List Nat) : (List.range xs.length).map (atPos xs) = xs := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp [atPos, List.getElem?_eq_getElem hi]


theorem inj_of_map (xs : List Nat) (f : Nat → Nat) (nd : (xs.map f).Nodup) :
    ∀ p ∈ xs, ∀ q ∈ xs, f p = f q → p = q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    intro p hp q hq e
    rcases List.mem_cons.mp hp with rfl|hp2 <;> rcases List.mem_cons.mp hq with rfl|hq
    · rfl
    · exact False.elim (no (List.mem_map.mpr ⟨_,hq,e.symm⟩))
    · exact False.elim (no (List.mem_map.mpr ⟨_,hp2,e⟩))
    · exact ih rest _ hp2 _ hq e

theorem draw_subset (cols : List Nat) (T : Nat) (xs : List Nat) (hx : xs ∈ draws cols T) :
    xs ⊆ cols := by
  induction T generalizing xs with
  | zero => simp [draws] at hx; simp [hx]
  | succ t ih =>
    simp only [draws,List.mem_flatMap,List.mem_map] at hx
    obtain ⟨l,hl,j,hj,rfl⟩ := hx
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hj
    · exact ih _ hl ha

def paired {X C : Type} (xs : List X) (cs : List C) :=
  xs.flatMap (fun x ↦ cs.map (fun c ↦ (x,c)))

theorem pair_mass {X C : Type} (xs : List X) (cs : List C) (cw : C → Nat) (f : X → Nat) :
    weighted (paired xs cs) (fun z ↦ cw z.2) (fun z ↦ f z.1) =
      weighted cs cw (fun _ ↦ 1) * total xs f := by
  induction xs with
  | nil => simp [paired, weighted,total]
  | cons x xs ih =>
    have e := weighted_const cs cw (f x)
    simp [paired,weighted,total,List.map_map,Function.comp_def,Nat.mul_add] at ih e ⊢
    rw [ih]
    rw [Nat.mul_comm (f x)] at e
    rw [e]

end C12.Sampling
