import LeafTesting.Protocol.VisiblePolicy

namespace C12.Stable
open C12.Protocol

/-- Changing a label cannot affect whether that position is ever probed.
    After its first probe the continuation may change arbitrarily. -/
theorem probe_stable (policy : Policy) (row : Nat → Bool) (env : Nat → Fin 4)
    (fuel : Nat) (hist : History) (remaining : List Nat) (p : Nat) (v : Fin 4) :
    p ∈ probePositions (execute policy row (setNoise env p v) fuel hist remaining) ↔
    p ∈ probePositions (execute policy row env fuel hist remaining) := by
  induction fuel generalizing hist remaining with
  | zero => rfl
  | succ fuel ih =>
    simp only [execute]
    split
    · rfl
    next he =>
      split
      · simp only [probePositions, List.mem_cons]
        by_cases hp : (policy hist remaining he).1.val = p
        · simp only [hp, true_or]
        · have hnoise : setNoise env p v (policy hist remaining he).1.val =
              env (policy hist remaining he).1.val := ite_eq_right hp
          simp only [hnoise, ih]
      · exact ih _ _

theorem probes_sublist (obs : History) : (probePositions obs).Sublist (processed obs) := by
  induction obs with
  | nil => exact .slnil
  | cons action obs ih =>
    cases action with
    | skip p => exact .cons p ih
    | probe p _ => exact .cons_cons p ih

theorem probes_nodup (policy : Policy) (row : Nat → Bool) (env : Nat → Fin 4)
    (hist : History) (coords : List Nat) (nd : coords.Nodup) :
    (probePositions (execute policy row env coords.length hist coords)).Nodup :=
  (execute_exact_once policy row env hist coords nd).1.sublist (probes_sublist _)

end C12.Stable
