import LeafTesting.Protocol.VisiblePolicy
namespace C12.Adaptive
open Protocol
abbrev Env := Nat → Fin 4
variable (xs : List Nat) (a : Env)

theorem add (f g : Env → Nat) :
    productSum xs a (fun e ↦ f e + g e) = productSum xs a f + productSum xs a g := by
  induction xs generalizing a <;> simp_all only [productSum, sumFour] <;> omega

theorem scale (d : Nat) (f : Env → Nat) :
    productSum xs a (fun e ↦ d * f e) = d * productSum xs a f := by
  induction xs generalizing a <;> simp_all only [productSum, sumFour, Nat.mul_add]

theorem permSum {l r : List Nat} (h : l.Perm r) : l.sum = r.sum := by
  induction h <;> simp_all [Nat.add_left_comm] <;> omega

theorem expand (ps : List Nat) (f : Nat → Nat) (nd : ps.Nodup) (nx : xs.Nodup)
    (sub : ps ⊆ xs) :
    (ps.map f).sum = (xs.map fun p ↦ if p ∈ ps then f p else 0).sum := by
  have eq : ps.Perm (xs.filter fun p ↦ decide (p ∈ ps)) := by
    apply (List.perm_ext_iff_of_nodup nd (nx.filter _)).mpr
    intro p
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hp ↦ ⟨sub hp,hp⟩, And.right⟩
  rw [permSum (eq.map f)]
  clear eq nx sub
  induction xs with
  | nil => rfl
  | cons p ys ih => by_cases h : p ∈ ps <;> simp [h, ih]

theorem quarter (nd : xs.Nodup) (p : Nat) (hp : p ∈ xs) (f : Env → Nat)
    (inv : ∀ e v, f (setNoise e p v) = f e) :
    4 * productSum xs a (fun e ↦ if e p == 3 then f e else 0) = productSum xs a f := by
  simpa only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, productSum_constant,
    Nat.mul_zero, Nat.zero_add, Nat.one_mul] using
    productSum_branch xs nd p hp a false (fun _ ↦ 0) f (fun _ _ ↦ rfl) inv

theorem linear (ps : List Nat) (f g : Env → Nat → Nat)
    (point : ∀ p ∈ ps, 4 * productSum xs a (fun e ↦ f e p) =
      productSum xs a (fun e ↦ g e p)) :
    4 * productSum xs a (fun e ↦ (ps.map (f e)).sum) =
      productSum xs a (fun e ↦ (ps.map (g e)).sum) := by
  induction ps with
  | nil => simp [productSum_constant]
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, add, Nat.mul_add]
    rw [point p (by simp), ih (fun q h ↦ point q (by simp [h]))]

end C12.Adaptive
