import LeafTesting.Foundations.FiniteAveraging
namespace C12.Adaptive
open Protocol Indexed

theorem swapTable {I : Type} (xs : List Nat) (a : Env) (is : List I) (w : I → Nat)
    (f : I → Env → Nat) :
    weighted is w (fun i ↦ productSum xs a (f i)) =
      productSum xs a (fun e ↦ weighted is w (fun i ↦ f i e)) := by
  induction xs generalizing a <;> simp only [productSum, sumFour, weighted_add, *]

theorem tableWitness (xs : List Nat) (a : Env) (f g : Env → Nat)
    (avg : productSum xs a f ≤ productSum xs a g) : ∃ e, f e ≤ g e := by
  induction xs generalizing a with
  | nil => exact ⟨a,avg⟩
  | cons p ps ih =>
    apply Classical.byContradiction
    intro no
    have lt (v : Fin 4) : productSum ps (setNoise a p v) g <
        productSum ps (setNoise a p v) f :=
      Nat.lt_of_not_ge (fun h ↦ no (ih _ h))
    simp only [productSum, sumFour] at avg
    have h0 := lt 0
    have h1 := lt 1
    have h2 := lt 2
    have h3 := lt 3
    omega

theorem jointWitness {I : Type} (is : List I) (w : I → Nat) (xs : List Nat) (a : Env)
    (f g : I → Env → Nat) (d : Nat) (pos : 0 < weighted is w (fun _ ↦ 1))
    (avg : weighted is w (fun i ↦ productSum xs a (f i)) + d ≤
      weighted is w (fun i ↦ productSum xs a (g i))) :
    ∃ i ∈ is, 0 < w i ∧ ∃ e, (weighted is w (fun _ ↦ 1) * 4^xs.length) * f i e + d ≤
      (weighted is w (fun _ ↦ 1) * 4^xs.length) * g i e := by
  let W := weighted is w (fun _ ↦ 1)
  have h := extract is w (fun i ↦ W * productSum xs a (f i) + d)
    (fun i ↦ W * productSum xs a (g i)) pos (by
      rw [weighted_add, weighted_const is w d, weighted_scale, weighted_scale, Nat.mul_comm d]
      exact (Nat.mul_add W _ _ ▸ Nat.mul_le_mul_left W avg))
  obtain ⟨i,hi,hw,bi⟩ := h
  refine ⟨i,hi,hw, tableWitness xs a _ _ ?_⟩
  rw [add, scale, productSum_constant, scale]
  rw [Nat.mul_comm _ (4^xs.length), Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ bi

theorem fixed_labels {I Coin : Type} (is : List I) (w : I → Nat)
    (Wpos : 0 < weighted is w (fun _ ↦ 1)) (rows : I → Nat → Bool)
    (xs : List Nat) (nd : xs.Nodup) (a : Env)
    (coins : List Coin) (cw : Coin → Nat) (pol : Coin → Policy)
    (n k d cap : Nat) (hk : 0 < k)
    (uniform : ∀ i ∈ is, d ≤ min (2 * (hits (rows i) xs - (k-1))) (n - (k-1)))
    (tail : ∀ s : List Nat, s.length ≤ n → s.Nodup → s ⊆ xs →
      rowTail is w rows k s ≤ cap) :
    let Z := weighted is w (fun _ ↦ 1) * 4^xs.length
    let V := weighted coins cw (fun _ ↦ 1)
    ∃ i ∈ is, 0 < w i ∧ ∃ e,
      Z * (2 * Trace.comparator (rows i) e xs * V) +
        d * (4^xs.length * weighted is w (fun _ ↦ 1) - 4^(k-1) * (cap * 4^xs.length)) * V ≤
      Z * (2 * weighted coins cw (fun c ↦
        Trace.learner (rows i) e (play xs (pol c) (rows i) e))) := by
  let V := weighted coins cw (fun _ ↦ 1)
  have b := fixed_pool_coins xs a is w rows coins cw pol nd n k d cap hk uniform tail
  apply jointWitness is w xs a
    (fun i e ↦ 2 * Trace.comparator (rows i) e xs * V)
    (fun i e ↦ 2 * weighted coins cw (fun c ↦
      Trace.learner (rows i) e (play xs (pol c) (rows i) e))) _ Wpos
  unfold risk base at b
  rw [Nat.add_mul, weighted_swap coins is] at b
  have sm (f : Env → Nat) : productSum xs a (fun e ↦ 2 * f e * V) =
      V * (2 * productSum xs a f) := by
    simp only [Nat.mul_comm _ V, scale]
  simp only [sm, scale, ← swapTable xs a coins cw, weighted_scale]
  rw [Nat.mul_comm V]
  exact b
end C12.Adaptive
