import LeafTesting.Probing.WholeTree

/- Independent check that using h = T retains exactly the first n probes.
   The comparator runs to the end of the tree, even after budget exhaustion. -/
namespace C12.Audit
variable {Pos : Type}

def allProbes (row : Pos → Bool) (noise : Pos → Fin 4) : Tree Pos → List Pos
  | .stop => []
  | .skip _ t => allProbes row noise t
  | .probe p z o =>
    p :: (if row p || noise p == 3 then allProbes row noise o else allProbes row noise z)

theorem prefix_aux (coords : List Pos) (row : Pos → Bool) (noise : Pos → Fin 4)
    (t : Tree Pos) (used : List Pos) (h n : Nat)
    (valid : FreshTree used t) (cover : TreeCovered coords t)
    (nd : used.Nodup) (sub : used ⊆ coords) (fuel : coords.length ≤ used.length + h) :
    preRun row noise h n t = (allProbes row noise t).take n := by
  induction t generalizing used h n with
  | stop => cases h <;> cases n <;> simp [preRun, allProbes]
  | skip p t ih =>
    simp only [FreshTree, TreeCovered] at valid cover
    have nd' := List.nodup_cons.mpr (And.intro valid.1 nd)
    have sub' : p :: used ⊆ coords := List.cons_subset.mpr ⟨cover.1, sub⟩
    have le := nd'.length_le_of_subset sub'
    simp only [List.length_cons] at le
    cases h with
    | zero => omega
    | succ h =>
      cases n with
      | zero => simp [preRun]
      | succ n =>
        exact ih (p::used) h (n+1) valid.2 cover.2 nd' sub' (by simp only [List.length_cons]; omega)
  | probe p z o iz io =>
    simp only [FreshTree, TreeCovered] at valid cover
    have nd' := List.nodup_cons.mpr (And.intro valid.1 nd)
    have sub' : p :: used ⊆ coords := List.cons_subset.mpr ⟨cover.1, sub⟩
    have le := nd'.length_le_of_subset sub'
    simp only [List.length_cons] at le
    cases h with
    | zero => omega
    | succ h =>
      cases n with
      | zero => simp [preRun]
      | succ n =>
        have fuel' : coords.length ≤ (p::used).length + h := by simp only [List.length_cons]; omega
        simp only [preRun, allProbes, List.take_succ_cons]
        split
        · exact congrArg (List.cons p) (io _ h n valid.2.2 cover.2.2 nd' sub' fuel')
        · exact congrArg (List.cons p) (iz _ h n valid.2.1 cover.2.1 nd' sub' fuel')

theorem horizon_prefix (coords : List Pos) (row : Pos → Bool) (noise : Pos → Fin 4)
    (t : Tree Pos) (n : Nat) (valid : FreshTree [] t) (cover : TreeCovered coords t) :
    preRun row noise coords.length n t = (allProbes row noise t).take n :=
  prefix_aux coords row noise t [] coords.length n valid cover (by simp) (by simp) (by simp)


/-- The coin weights do not depend on the hidden row or the prefilled table.
    For positive total weights, divide by W_rows * W_coins * 4^coords.length. -/
theorem finite_coin_prefix_bound [DecidableEq Pos] {Coin : Type}
    (rows : List (Pos → Bool)) (prior : (Pos → Bool) → Nat)
    (coins : List Coin) (coinWeight : Coin → Nat) (policy : Coin → Tree Pos)
    (coords : List Pos) (nd : coords.Nodup) (noise : Pos → Fin 4)
    (n k cap : Nat) (hk : 0 < k)
    (legal : ∀ c ∈ coins, FreshTree [] (policy c) ∧ TreeCovered coords (policy c))
    (tail : ∀ s : List Pos, s.length ≤ n → s.Nodup →
      weighted rows prior (fun row ↦ indicator row k s) ≤ cap) :
    weighted rows prior (fun row ↦ weighted coins coinWeight (fun c ↦
      productSum coords noise (fun env ↦
        indicator row k ((allProbes row env (policy c)).take n)))) ≤
    (4^(k-1) * (cap * 4^coords.length)) * weighted coins coinWeight (fun _ ↦ 1) := by
  apply prior_cap rows coins prior coinWeight
    (fun row c ↦ productSum coords noise (fun env ↦
      indicator row k ((allProbes row env (policy c)).take n)))
  intro c hc
  obtain ⟨valid, cover⟩ := legal c hc
  have eq := fun row env ↦ horizon_prefix coords row env (policy c) n valid cover
  simpa only [eq] using preassigned_prior_bound rows prior coords nd noise n k cap
    (policy c) valid cover hk tail

end C12.Audit
