import LeafTesting.Probing.Horizon

namespace C12.Protocol

/-- A skip carries no label; a probe carries exactly its observed label. -/
inductive Observation where
  | skip (position : Nat)
  | probe (position : Nat) (label : Bool)

abbrev History := List Observation

/-- A policy can inspect the visible history and unused position indices.
    The public input pool and one coin outcome are fixed when it is built. -/
abbrev Policy := (history : History) → (remaining : List Nat) →
  remaining ≠ [] → {p : Nat // p ∈ remaining} × Bool

/-- False means skip; true means probe. -/
def compile (policy : Policy) : Nat → History → List Nat → Tree Nat
  | 0, _, _ => .stop
  | fuel+1, history, remaining =>
    if he : remaining = [] then .stop
    else
      let choice := policy history remaining he
      let p := choice.1.val
      let rest := remaining.erase p
      if choice.2 then
        .probe p (compile policy fuel (.probe p false :: history) rest)
          (compile policy fuel (.probe p true :: history) rest)
      else .skip p (compile policy fuel (.skip p :: history) rest)

end C12.Protocol

namespace C12.Protocol

theorem compile_legal (policy : Policy) (fuel : Nat) (history : History)
    (remaining used coords : List Nat) (nd : remaining.Nodup)
    (disjoint : ∀ p ∈ remaining, p ∉ used) (sub : remaining ⊆ coords) :
    FreshTree used (compile policy fuel history remaining) ∧
      TreeCovered coords (compile policy fuel history remaining) := by
  induction fuel generalizing history remaining used with
  | zero => simp [compile, FreshTree, TreeCovered]
  | succ fuel ih =>
    simp only [compile]
    split
    · simp [FreshTree, TreeCovered]
    next he =>
      let choice := policy history remaining he
      let p := choice.1.val
      have pmem : p ∈ remaining := choice.1.property
      have fresh : p ∉ used := disjoint p pmem
      have inc : p ∈ coords := sub pmem
      have nd' : (remaining.erase p).Nodup := nd.erase p
      have sub' : remaining.erase p ⊆ coords := fun x hx ↦ sub (List.erase_subset hx)
      have dis' : ∀ q ∈ remaining.erase p, q ∉ p::used := by
        intro q hq
        have hq' : q ≠ p ∧ q ∈ remaining := (nd.mem_erase_iff).mp hq
        simp only [List.mem_cons, not_or]
        exact ⟨hq'.1, disjoint q hq'.2⟩
      split
      · have a := ih (.probe p false :: history) (remaining.erase p) (p::used) nd' dis' sub'
        have b := ih (.probe p true :: history) (remaining.erase p) (p::used) nd' dis' sub'
        exact ⟨⟨fresh, a.1, b.1⟩, ⟨inc, a.2, b.2⟩⟩
      · have a := ih (.skip p :: history) (remaining.erase p) (p::used) nd' dis' sub'
        exact ⟨⟨fresh, a.1⟩, ⟨inc, a.2⟩⟩
end C12.Protocol


namespace C12.Protocol
/-- Direct protocol execution, independently defined from tree compilation. -/
def execute (policy : Policy) (row : Nat → Bool) (noise : Nat → Fin 4) :
    Nat → History → List Nat → List Observation
  | 0, _, _ => []
  | fuel+1, history, remaining =>
    if he : remaining = [] then []
    else
      let choice := policy history remaining he
      let p := choice.1.val
      let rest := remaining.erase p
      if choice.2 then
        let y := row p || noise p == 3
        .probe p y :: execute policy row noise fuel (.probe p y :: history) rest
      else .skip p :: execute policy row noise fuel (.skip p :: history) rest

def probePositions : List Observation → List Nat
  | [] => []
  | .skip _ :: rest => probePositions rest
  | .probe p _ :: rest => p :: probePositions rest

def processed : List Observation → List Nat
  | [] => []
  | .skip p :: rest => p :: processed rest
  | .probe p _ :: rest => p :: processed rest

theorem execute_tree_agree (policy : Policy) (row : Nat → Bool) (noise : Nat → Fin 4)
    (fuel : Nat) (history : History) (remaining : List Nat) :
    probePositions (execute policy row noise fuel history remaining) =
      Audit.allProbes row noise (compile policy fuel history remaining) := by
  induction fuel generalizing history remaining with
  | zero => rfl
  | succ fuel ih =>
    simp only [execute, compile]
    split
    · rfl
    next he =>
      split
      · simp only [probePositions, Audit.allProbes]
        split <;> rename_i hy
        · have e : (row (policy history remaining he).1.val || noise (policy history remaining he).1.val == 3) = true := by simpa using hy
          simp only [e]
          exact congrArg (List.cons _) (ih _ _)
        · have e : (row (policy history remaining he).1.val || noise (policy history remaining he).1.val == 3) = false := by simpa using hy
          simp only [e]
          exact congrArg (List.cons _) (ih _ _)
      · simp only [probePositions, Audit.allProbes]
        exact ih _ _
end C12.Protocol



namespace C12.Protocol
theorem execute_processes_all (policy : Policy) (row : Nat → Bool) (noise : Nat → Fin 4)
    (fuel : Nat) (history : History) (remaining : List Nat) (enough : remaining.length ≤ fuel) :
    (processed (execute policy row noise fuel history remaining)).Perm remaining := by
  induction fuel generalizing history remaining with
  | zero =>
    have h : remaining = [] := by cases remaining <;> simp_all
    simp [h, execute, processed]
  | succ fuel ih =>
    simp only [execute]
    split
    · rename_i he
      simp [he, processed]
    next he =>
      let choice := policy history remaining he
      let p := choice.1.val
      have pmem : p ∈ remaining := choice.1.property
      have remaining_bound : (remaining.erase p).length ≤ fuel := by
        have q := List.length_erase_of_mem pmem
        have ne : 0 < remaining.length := List.length_pos_iff.mpr he
        omega
      split
      · simp only [processed]
        apply List.Perm.trans _ (List.perm_cons_erase pmem).symm
        apply List.Perm.cons
        exact ih _ _ remaining_bound
      · simp only [processed]
        apply List.Perm.trans _ (List.perm_cons_erase pmem).symm
        apply List.Perm.cons
        exact ih _ _ remaining_bound
end C12.Protocol

namespace C12.Protocol
theorem visible_policy_coin_bound {Coin : Type}
    (rows : List (Nat → Bool)) (prior : (Nat → Bool) → Nat)
    (coins : List Coin) (coinWeight : Coin → Nat) (policy : Coin → Policy)
    (coords : List Nat) (nd : coords.Nodup) (noise : Nat → Fin 4)
    (n k cap : Nat) (hk : 0 < k)
    (tail : ∀ s : List Nat, s.length ≤ n → s.Nodup →
      weighted rows prior (fun row ↦ indicator row k s) ≤ cap) :
    weighted rows prior (fun row ↦ weighted coins coinWeight (fun c ↦
      productSum coords noise (fun env ↦ indicator row k
        ((probePositions (execute (policy c) row env coords.length [] coords)).take n)))) ≤
      (4^(k-1) * (cap * 4^coords.length)) * weighted coins coinWeight (fun _ ↦ 1) := by
  have legal : ∀ c ∈ coins, FreshTree [] (compile (policy c) coords.length [] coords) ∧
      TreeCovered coords (compile (policy c) coords.length [] coords) := by
    intro c _
    exact compile_legal (policy c) coords.length [] coords [] coords nd (by simp) (by simp)
  have bound := Audit.finite_coin_prefix_bound rows prior coins coinWeight
    (fun c ↦ compile (policy c) coords.length [] coords) coords nd noise n k cap hk legal tail
  simpa only [execute_tree_agree] using bound
end C12.Protocol

namespace C12.Protocol
theorem execute_exact_once (policy : Policy) (row : Nat → Bool) (noise : Nat → Fin 4)
    (history : History) (coords : List Nat) (nd : coords.Nodup) :
    let donePositions := processed (execute policy row noise coords.length history coords)
    donePositions.Nodup ∧ ∀ p, p ∈ donePositions ↔ p ∈ coords := by
  have q := execute_processes_all policy row noise coords.length history coords (by omega)
  exact ⟨q.nodup_iff.mpr nd, fun _ ↦ q.mem_iff⟩
end C12.Protocol
