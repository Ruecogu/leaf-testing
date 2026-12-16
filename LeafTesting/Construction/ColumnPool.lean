import LeafTesting.Dimension.ImageDimension
import LeafTesting.Protocol.Empirical
namespace C12.Columns
open Indexed Dim Empirical Protocol

theorem project_nd (xs : List Nat) (col : Nat → Nat)
    (inj : ∀ p ∈ xs, ∀ q ∈ xs, col p = col q → p = q)
    (s : List Nat) (nd : s.Nodup) (sub : s ⊆ xs) : (s.map col).Nodup := by
  induction s with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp,ns⟩ := List.nodup_cons.mp nd
    have incl : ps ⊆ xs := fun _ h ↦ sub (List.mem_cons_of_mem p h)
    refine List.nodup_cons.mpr ⟨?_,ih ns incl⟩
    intro e
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp e
    exact hp ((inj q (incl hq) p (sub (by simp)) eq) ▸ hq)

theorem projected_tail (is : List Nat) (w : Nat → Nat) (rows : Nat → Nat → Bool)
    (col : Nat → Nat) (s : List Nat) (k : Nat) :
    rowTail is w (fun i ↦ rows i ∘ col) k s = rowTail is w rows k (s.map col) := by
  simp [rowTail, indicator, hits, List.filter_map]
  rfl

/-- Within one block the table bounds concern columns. A good list maps positions
    injectively into those columns. The hindsight comparator ranges over all blocks. -/
theorem block_fixed_Q {Coin : Type} (t b : Nat) (A : Table) (hb : t ≤ b)
    (is : List Nat) (w : Nat → Nat) (pos : 0 < weighted is w (fun _ ↦ 1))
    (validRows : ∀ i ∈ is, 1 ≤ i ∧ i ≤ b^5)
    (xs : List Nat) (nd : xs.Nodup) (x : Nat → Subtype (domain t))
    (same : ∀ p ∈ xs, (x p).val.1 = b)
    (inj : ∀ p ∈ xs, ∀ q ∈ xs, (x p).val.2 = (x q).val.2 → p = q)
    (coins : List Coin) (cw : Coin → Nat) (pol : Coin → Policy)
    (n k d cap : Nat) (hk : 0 < k)
    (uniform : ∀ i ∈ is,
      d ≤ min (2 * (hits (A b i) (xs.map (fun p ↦ (x p).val.2)) - (k-1))) (n - (k-1)))
    (tail : ∀ s : List Nat, s.length ≤ n → s.Nodup → (∀ j ∈ s, 1 ≤ j ∧ j ≤ b^3) →
      rowTail is w (A b) k s ≤ cap) :
    let Z := weighted is w (fun _ ↦ 1) * 4^xs.length
    let V := weighted coins cw (fun _ ↦ 1)
    ∃ y : Nat → Bool,
      Z * (2 * Q (evaluate t A) x xs y * V) +
        d * (4^xs.length * weighted is w (fun _ ↦ 1) - 4^(k-1) * (cap * 4^xs.length)) * V ≤
      Z * (2 * weighted coins cw (fun c ↦ fixedLoss xs (pol c) y)) := by
  let col := fun p ↦ (x p).val.2
  apply fixed_Q (evaluate t A) x is w pos (fun i ↦ A b i ∘ col)
    xs nd _ coins cw pol n k d cap hk
  · simpa [hits, List.filter_map, col] using uniform
  · intro s len ns sub
    rw [projected_tail]
    apply tail _ (by simpa) (project_nd xs col inj s ns sub)
    intro j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    have ok := (x p).property.2
    rw [same p (sub hp)] at ok
    exact ok
  · intro i hi
    refine ⟨⟨family t A (some (b,i)),some (b,i),⟨hb,validRows i hi⟩,rfl⟩,?_⟩
    intro p hp
    change block A (some (b,i)) ((x p).val.1,(x p).val.2) = A b i (x p).val.2
    simp [block, same p hp]

end C12.Columns
