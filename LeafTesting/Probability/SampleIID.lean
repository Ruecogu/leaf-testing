import LeafTesting.Probability.NoiseList
namespace C12.Sampling
open Adaptive

private theorem total_left {α : Type} (xs : List α) (a : Nat) (f : α → Nat) :
    total xs (fun x ↦ a * f x) = a * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, Nat.mul_add] at ih ⊢; exact ih

private theorem total_right {α : Type} (xs : List α) (a : Nat) (f : α → Nat) :
    total xs (fun x ↦ f x * a) = total xs f * a := by
  simp only [Nat.mul_comm _ a, total_left]

theorem draws_prod (cs : List Nat) (T : Nat) (g : Nat → Nat → Nat) :
    total (draws cs T) (fun l ↦ ((List.range T).map (fun j ↦ g j (atPos l j))).prod) =
      ((List.range T).map (fun j ↦ total cs (g j))).prod := by
  induction T generalizing g with
  | zero => simp [draws, total]
  | succ T ih =>
    rw [total_step, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_def, List.prod_cons,
      atPos, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [total_right, total_left]
    exact congrArg (fun z ↦ total cs (g 0) * z) (ih (fun j ↦ g j.succ))

theorem iid_total (cs : List Nat) (T : Nat) (f : Nat → Nat → Fin 4 → Nat) :
    total (draws cs T) (fun l ↦ total (noiseList (List.range T) (fun _ ↦ 0))
      (fun e ↦ ((List.range T).map (fun j ↦ f j (atPos l j) (e j))).prod)) =
      ((List.range T).map (fun j ↦ total cs (fun c ↦ sumFour (f j c)))).prod := by
  rw [← draws_prod cs T (fun j c ↦ sumFour (f j c))]
  apply congrArg (total (draws cs T))
  funext l
  exact noise_prod _ _ (fun j ↦ f j (atPos l j)) List.nodup_range

end C12.Sampling
