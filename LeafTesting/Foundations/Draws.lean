import LeafTesting.Probing.Comparison
namespace C12.Sampling

def draws (cols : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | t+1 => (draws cols t).flatMap (fun xs ↦ cols.map (fun j ↦ j::xs))

def total {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem total_step (cols : List Nat) (t : Nat) (f : List Nat → Nat) :
    total (draws cols (t+1)) f =
      total (draws cols t) (fun xs ↦ total cols (fun j ↦ f (j::xs))) := by
  rw [draws]
  generalize draws cols t = l
  induction l with
  | nil => rfl
  | cons a l ih => simp [total, List.map_map, Function.comp_def] at ih ⊢; exact ih

theorem total_const {α : Type} (xs : List α) (a : Nat) :
    total xs (fun _ ↦ a) = xs.length*a := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,Nat.succ_mul,Nat.add_comm] at ih ⊢; exact ih

theorem draws_length (cols : List Nat) (t : Nat) : (draws cols t).length = cols.length^t := by
  induction t with
  | zero => simp [draws]
  | succ t ih =>
    have h := total_step cols t (fun _ ↦ 1)
    simp only [total_const, Nat.mul_one, ih] at h
    rw [Nat.pow_succ]
    exact h

theorem draw_length (cols : List Nat) (t : Nat) (xs : List Nat) (hx : xs ∈ draws cols t) :
    xs.length = t := by
  induction t generalizing xs with
  | zero => simp [draws] at hx; simp [hx]
  | succ t ih =>
    simp only [draws,List.mem_flatMap,List.mem_map] at hx
    obtain ⟨l,hl,j,_,rfl⟩ := hx
    simp [ih _ hl]

end C12.Sampling
