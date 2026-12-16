import LeafTesting.UpperBound.SharedDraw
import LeafTesting.Marginal.BerUpper

namespace C12.Matrix.Ber
open Panels MeasureTheory OrderPolicy Empirical
noncomputable section
variable {T d : ℕ} (G : (Fin T → X) → Draw)

def pick (s : Fin T → X) := Classical.choose (Shared.simulate (G s).law)
def direct : Learner ℝ :=
  fun z ↦ toPool (policyOf (fun xs ↦
    let s := decode T xs
    (G s).tree (pick G s z)))

theorem direct_legal : Admissible (direct G) := by
  intro xs hist rem ne c
  let s := decode T xs
  let E := {i : (G s).A | toPool (policyOf (fun _ ↦ (G s).tree i)) xs hist rem ne = c}
  have m := (Classical.choose_spec (Shared.simulate (G s).law)).1 E
  cases rem with
  | nil => exact False.elim (ne rfl)
  | cons j js => exact m

theorem direct_eval (s : Fin T → X) (ys : List Bool) (f : List Bool → ℝ) :
    Integrable (fun z ↦ f (play ((G s).tree (pick G s z)) ys)) Shared.coin ∧
    (∫ z, f (play ((G s).tree (pick G s z)) ys) ∂Shared.coin) = eval (G s) ys f :=
  (Classical.choose_spec (Shared.simulate (G s).law)).2 (fun i ↦ f (play ((G s).tree i) ys))

theorem direct_score (ok : ∀ s, Fits d s (G s)) (x : ℕ → X) (y : ℕ → Bool) (h : H) :
    let loss := fun z ↦ (fixedLoss (List.range T) (direct G z ((List.range T).map x)) y : ℝ)
    Integrable loss Shared.coin ∧
    (∫ z, loss z ∂Shared.coin) - (errors (List.range T) (predict h ∘ x) y : ℝ)
      ≤ paperEnvelope d T (fun j ↦ x j) := by
  intro loss
  let s := fun j : Fin T ↦ x j
  let v := fun j : Fin T ↦ y j
  have e : loss = fun z ↦ Panels.cost (List.ofFn v)
      (play ((G s).tree (pick G s z)) (List.ofFn v)) := by
    funext z
    unfold loss direct
    rw [plan_score,decode_eq,range_map T y]
    · rw [List.length_range,decode_eq]
      exact (ok s).1 _
  rw [e]
  obtain ⟨hi,q⟩ := direct_eval G s (List.ofFn v) (Panels.cost (List.ofFn v))
  refine ⟨hi,?_⟩
  rw [q,← game_cost T x y h]
  exact (ok s).2 v h

end
end C12.Matrix.Ber
