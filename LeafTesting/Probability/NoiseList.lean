import LeafTesting.Construction.FiniteClass
namespace C12.Sampling
open Adaptive

def noiseList (xs : List Nat) (a : Env) : List Env :=
  match xs with
  | [] => [a]
  | x::ys => noiseList ys (setNoise a x 0) ++ noiseList ys (setNoise a x 1) ++
      noiseList ys (setNoise a x 2) ++ noiseList ys (setNoise a x 3)

theorem noise_total (xs : List Nat) (a : Env) (f : Env → Nat) :
    total (noiseList xs a) f = productSum xs a f := by
  induction xs generalizing a with
  | nil => simp [total, noiseList, productSum]
  | cons x xs ih =>
    unfold total at *
    simp only [noiseList, List.map_append, List.sum_append, ih, productSum, sumFour]

theorem noise_length (xs : List Nat) (a : Env) : (noiseList xs a).length = 4^xs.length := by
  simpa only [total_const, productSum_constant, Nat.mul_one] using
    noise_total xs a (fun _ ↦ 1)

private theorem peel (xs : List Nat) (a : Env) (j : Nat) (h : j ∉ xs)
    (g : Fin 4 → Nat) (F : Env → Nat) :
    productSum xs a (fun e ↦ g (e j) * F e) = g (a j) * productSum xs a F := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    obtain ⟨ne,hn⟩ := h
    simp only [productSum, sumFour, ih _ hn, setNoise, ite_eq_right ne, Nat.mul_add]

theorem noise_prod (xs : List Nat) (a : Env) (f : Nat → Fin 4 → Nat) (nd : xs.Nodup) :
    total (noiseList xs a) (fun e ↦ (xs.map (fun j ↦ f j (e j))).prod) =
      (xs.map (fun j ↦ sumFour (f j))).prod := by
  rw [noise_total]
  induction xs generalizing a with
  | nil => rfl
  | cons j xs ih =>
    have ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.prod_cons, productSum, sumFour, peel xs _ j fresh (f j),
      ih _ rest, Nat.add_mul]
    simp [setNoise]

end C12.Sampling
