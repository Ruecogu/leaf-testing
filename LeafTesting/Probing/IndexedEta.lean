import LeafTesting.Protocol.VisiblePolicy

namespace C12.Indexed

/-- Each row index retains its own weight, even if two row functions coincide. -/
def rowTail {I : Type} (indices : List I) (weight : I → Nat) (row : I → Nat → Bool)
    (k : Nat) (positions : List Nat) : Nat :=
  weighted indices weight (fun i ↦ indicator (row i) k positions)

theorem indexed_tree_bound {I : Type} (indices : List I) (weight : I → Nat)
    (row : I → Nat → Bool) (coords : List Nat) (nd : coords.Nodup)
    (noise : Nat → Fin 4) (n k cap : Nat) (t : Tree Nat)
    (valid : FreshTree [] t) (cover : TreeCovered coords t) (hk : 0 < k)
    (tail : ∀ s : List Nat, s.length ≤ n → s.Nodup → rowTail indices weight row k s ≤ cap) :
    weighted indices weight (fun i ↦ productSum coords noise
      (fun env ↦ indicator (row i) k (preRun (row i) env coords.length n t))) ≤
      4^(k-1) * (cap * 4^coords.length) := by
  have cmp := weighted_mono indices weight
    (fun i ↦ mass (row i) true coords.length n k t)
    (fun i ↦ 4^(k-1) * mass (row i) false coords.length n k t)
    (by intro i _; exact comparison (row i) coords.length n k t hk)
  rw [weighted_scale] at cmp
  have ref := prior_cap indices (outcomes coords.length n t) weight Prod.fst
    (fun i x ↦ indicator (row i) k x.2) cap (by
      intro x hx
      rcases x with ⟨w,s⟩
      exact tail s (outcomes_length coords.length n t w s hx)
        (outcomes_fresh coords.length n t [] valid w s hx).1)
  have eqref : weighted indices weight (fun i ↦ mass (row i) false coords.length n k t) =
      weighted indices weight (fun i ↦ weighted (outcomes coords.length n t) Prod.fst
        (fun x ↦ indicator (row i) k x.2)) := by
    congr 1
    funext i
    rw [← reference_equivalence, event_as_weighted]
  rw [eqref] at cmp
  rw [outcomes_weight (fun _ ↦ false)] at ref
  have eqactual : (fun i ↦ productSum coords noise
      (fun env ↦ indicator (row i) k (preRun (row i) env coords.length n t))) =
      (fun i ↦ mass (row i) true coords.length n k t) := by
    funext i
    exact preassigned_mass (row i) coords nd noise n k t [] valid cover
  rw [eqactual]
  exact Nat.le_trans cmp (Nat.mul_le_mul_left _ ref)

end C12.Indexed

namespace C12.Indexed
theorem outcomes_subset (coords : List Nat) (h n : Nat) (t : Tree Nat)
    (cover : TreeCovered coords t) (w : Nat) (s : List Nat)
    (mem : (w,s) ∈ outcomes h n t) : s ⊆ coords := by
  induction h generalizing n t w s with
  | zero => simp [outcomes] at mem; rw [mem.2]; simp
  | succ h ih =>
    cases n with
    | zero => simp [outcomes] at mem; rw [mem.2]; simp
    | succ n =>
      cases t with
      | stop => simp [outcomes] at mem; rw [mem.2]; simp
      | skip p t =>
        simp only [TreeCovered] at cover
        simp only [outcomes, List.mem_map] at mem
        obtain ⟨⟨v,u⟩, hu, heq⟩ := mem
        simp only [Prod.mk.injEq] at heq
        obtain ⟨_, rfl⟩ := heq
        exact ih (n+1) t cover.2 v u hu
      | probe p z o =>
        simp only [TreeCovered] at cover
        simp only [outcomes, List.mem_append, List.mem_map] at mem
        rcases mem with mem | mem
        · obtain ⟨⟨v,u⟩, hu, heq⟩ := mem
          simp only [Prod.mk.injEq] at heq
          obtain ⟨_, rfl⟩ := heq
          exact List.cons_subset.mpr ⟨cover.1, ih n z cover.2.1 v u hu⟩
        · obtain ⟨⟨v,u⟩, hu, heq⟩ := mem
          simp only [Prod.mk.injEq] at heq
          obtain ⟨_, rfl⟩ := heq
          exact List.cons_subset.mpr ⟨cover.1, ih n o cover.2.2 v u hu⟩
end C12.Indexed

namespace C12.Indexed
theorem indexed_tree_bound_on_pool {I : Type} (indices : List I) (weight : I → Nat)
    (row : I → Nat → Bool) (coords : List Nat) (nd : coords.Nodup)
    (noise : Nat → Fin 4) (n k cap : Nat) (t : Tree Nat)
    (valid : FreshTree [] t) (cover : TreeCovered coords t) (hk : 0 < k)
    (tail : ∀ s : List Nat, s.length ≤ n → s.Nodup → s ⊆ coords → rowTail indices weight row k s ≤ cap) :
    weighted indices weight (fun i ↦ productSum coords noise
      (fun env ↦ indicator (row i) k (preRun (row i) env coords.length n t))) ≤
      4^(k-1) * (cap * 4^coords.length) := by
  have cmp := weighted_mono indices weight
    (fun i ↦ mass (row i) true coords.length n k t)
    (fun i ↦ 4^(k-1) * mass (row i) false coords.length n k t)
    (by intro i _; exact comparison (row i) coords.length n k t hk)
  rw [weighted_scale] at cmp
  have ref := prior_cap indices (outcomes coords.length n t) weight Prod.fst
    (fun i x ↦ indicator (row i) k x.2) cap (by
      intro x hx
      rcases x with ⟨w,s⟩
      exact tail s (outcomes_length coords.length n t w s hx)
        (outcomes_fresh coords.length n t [] valid w s hx).1
        (outcomes_subset coords coords.length n t cover w s hx))
  have eqref : weighted indices weight (fun i ↦ mass (row i) false coords.length n k t) =
      weighted indices weight (fun i ↦ weighted (outcomes coords.length n t) Prod.fst
        (fun x ↦ indicator (row i) k x.2)) := by
    congr 1
    funext i
    rw [← reference_equivalence, event_as_weighted]
  rw [eqref] at cmp
  rw [outcomes_weight (fun _ ↦ false)] at ref
  have eqactual : (fun i ↦ productSum coords noise
      (fun env ↦ indicator (row i) k (preRun (row i) env coords.length n t))) =
      (fun i ↦ mass (row i) true coords.length n k t) := by
    funext i
    exact preassigned_mass (row i) coords nd noise n k t [] valid cover
  rw [eqactual]
  exact Nat.le_trans cmp (Nat.mul_le_mul_left _ ref)

end C12.Indexed

namespace C12.Indexed
/-- A maximum is attained over all sets represented by duplicate-free lists
    contained in the public pool; the witness is independent of any policy. -/
theorem finite_maximizer (coords : List Nat) (f : List Nat → Nat) (n b : Nat)
    (bound : ∀ s, s.length ≤ n → s.Nodup → s ⊆ coords → f s ≤ b) :
    ∃ s : List Nat, s.length ≤ n ∧ s.Nodup ∧ s ⊆ coords ∧
      ∀ u, u.length ≤ n → u.Nodup → u ⊆ coords → f u ≤ f s := by
  induction b with
  | zero =>
    refine ⟨[], by simp, by simp, by simp, fun u lu du su ↦ ?_⟩
    exact Nat.le_trans (bound u lu du su) (Nat.zero_le _)
  | succ b ih =>
    by_cases ex : ∃ s, s.length ≤ n ∧ s.Nodup ∧ s ⊆ coords ∧ f s = b+1
    · obtain ⟨s,ls,ds,ss,es⟩ := ex
      exact ⟨s,ls,ds,ss,fun u lu du su ↦ es.symm ▸ bound u lu du su⟩
    · apply ih
      intro s ls ds ss
      have ne : f s ≠ b+1 := fun eq ↦ ex ⟨s,ls,ds,ss,eq⟩
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (bound s ls ds ss) ne)

theorem rowTail_bounded {I : Type} (indices : List I) (weight : I → Nat)
    (row : I → Nat → Bool) (k : Nat) (s : List Nat) :
    rowTail indices weight row k s ≤ weighted indices weight (fun _ ↦ 1) := by
  apply weighted_mono
  intro i _
  unfold indicator
  split <;> omega

/-- Existence of the fixed-set maximum for indexed, integer-weighted rows. -/
theorem eta_maximizer {I : Type} (indices : List I) (weight : I → Nat)
    (row : I → Nat → Bool) (coords : List Nat) (n k : Nat) :
    ∃ s : List Nat, s.length ≤ n ∧ s.Nodup ∧ s ⊆ coords ∧
      ∀ u, u.length ≤ n → u.Nodup → u ⊆ coords →
        rowTail indices weight row k u ≤ rowTail indices weight row k s := by
  apply finite_maximizer coords (rowTail indices weight row k) n
    (weighted indices weight (fun _ ↦ 1))
  intro s _ _ _
  exact rowTail_bounded indices weight row k s
end C12.Indexed

namespace C12.Indexed
/-- A single maximizing fixed set serves every policy and every coin outcome. -/
theorem indexed_visible_eta {I Coin : Type} (indices : List I) (weight : I → Nat)
    (row : I → Nat → Bool) (coords : List Nat) (nd : coords.Nodup)
    (n k : Nat) (hk : 0 < k) :
    ∃ s : List Nat, s.length ≤ n ∧ s.Nodup ∧ s ⊆ coords ∧
      (∀ u, u.length ≤ n → u.Nodup → u ⊆ coords →
        rowTail indices weight row k u ≤ rowTail indices weight row k s) ∧
      ∀ (coins : List Coin) (coinWeight : Coin → Nat) (policy : Coin → Protocol.Policy)
        (noise : Nat → Fin 4),
      weighted indices weight (fun i ↦ weighted coins coinWeight (fun c ↦
        productSum coords noise (fun env ↦ indicator (row i) k
          ((Protocol.probePositions (Protocol.execute (policy c) (row i) env coords.length [] coords)).take n)))) ≤
        (4^(k-1) * (rowTail indices weight row k s * 4^coords.length)) *
          weighted coins coinWeight (fun _ ↦ 1) := by
  obtain ⟨s,ls,ds,ss,maximum⟩ := eta_maximizer indices weight row coords n k
  refine ⟨s,ls,ds,ss,maximum,?_⟩
  intro coins coinWeight policy noise
  apply prior_cap indices coins weight coinWeight
    (fun i c ↦ productSum coords noise (fun env ↦ indicator (row i) k
      ((Protocol.probePositions (Protocol.execute (policy c) (row i) env coords.length [] coords)).take n)))
  intro c hc
  have legal := Protocol.compile_legal (policy c) coords.length [] coords [] coords nd (by simp) (by simp)
  have b := indexed_tree_bound_on_pool indices weight row coords nd noise n k
    (rowTail indices weight row k s) (Protocol.compile (policy c) coords.length [] coords)
    legal.1 legal.2 hk maximum
  have eq : ∀ i env,
      (Protocol.probePositions (Protocol.execute (policy c) (row i) env coords.length [] coords)).take n =
        preRun (row i) env coords.length n (Protocol.compile (policy c) coords.length [] coords) := by
    intro i env
    rw [Protocol.execute_tree_agree]
    exact (Audit.horizon_prefix coords (row i) env _ n legal.1 legal.2).symm
  simpa only [eq] using b
end C12.Indexed

namespace C12.Indexed
theorem rowTail_order_free {I : Type} (indices : List I) (weight : I → Nat)
    (row : I → Nat → Bool) (k : Nat) {s t : List Nat} (perm : s.Perm t) :
    rowTail indices weight row k s = rowTail indices weight row k t := by
  unfold rowTail
  congr 1
  funext i
  unfold indicator hits
  rw [(perm.filter (row i)).length_eq]

/-- Equal row sets do not identify indices or erase their individual weights. -/
theorem repeated_rows_counted :
    rowTail [0,1] (fun i : Nat ↦ if i = 0 then 2 else 3)
      (fun _ : Nat ↦ fun p : Nat ↦ p == 7) 1 [7] = 5 := by decide
end C12.Indexed
