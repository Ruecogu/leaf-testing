import LeafTesting.Probing.ProbeModel
namespace C12.Probe

theorem eta_exists {I : Type} [Fintype I] (w : I → ℝ) (r : I → Nat → Bool)
    (xs : List Nat) (n k : Nat) :
    ∃ s : List Nat, s.length ≤ n ∧ s.Nodup ∧ s ⊆ xs ∧
      ∀ u : List Nat, u.length ≤ n → u.Nodup → u ⊆ xs → score w r k u ≤ score w r k s := by
  classical
  let vec := fun (u : List Nat) (i : I) ↦ decide (k ≤ hits (r i) u)
  let value := fun v : I → Bool ↦ ∑ i, w i * (if v i then (1 : ℝ) else 0)
  have eq (u : List Nat) : score w r k u = value (vec u) := by
    simp [score, indicator, value, vec, apply_ite Nat.cast]
  let ok := fun v : I → Bool ↦ ∃ s : List Nat, s.length ≤ n ∧ s.Nodup ∧ s ⊆ xs ∧ vec s = v
  let feasible := Finset.univ.filter ok
  have mem (v : I → Bool) : v ∈ feasible ↔ ok v := by simp [feasible]
  have nonempty : feasible.Nonempty :=
    ⟨vec [], (mem _).mpr ⟨[], by simp, by simp, by simp, rfl⟩⟩
  obtain ⟨v, hv, maximum⟩ := feasible.exists_max_image value nonempty
  obtain ⟨s, len, nd, sub, rfl⟩ := (mem v).mp hv
  refine ⟨s, len, nd, sub, ?_⟩
  intro u l d t
  rw [eq, eq]
  exact maximum (vec u) ((mem _).mpr ⟨u, l, d, t, rfl⟩)

end C12.Probe
