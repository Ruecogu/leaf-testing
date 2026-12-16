import LeafTesting.Probing.ProbeModel
namespace C12.Probe
open Protocol C12.Matrix Sampling

theorem compare_row (xs : List Nat) (nd : xs.Nodup) (n k : Nat) (hk : 0 < k)
    (π : Policy) (r : Nat → Bool) :
    chance xs n k π r r ≤ (4:ℝ)^(k-1)*chance xs n k π r (fun _ ↦ false) := by
  let t := compile π xs.length [] xs
  have legal := compile_legal π xs.length [] xs [] xs nd (by simp) (by simp)
  have eq (g : Nat → Bool) (e : Adaptive.Env) :
      first xs n π g e = preRun g e xs.length n t := by
    rw [Audit.horizon_prefix xs g e t n legal.1 legal.2]
    unfold first Adaptive.play
    rw [execute_tree_agree]
  have h := comparison r xs.length n k t hk
  rw [← preassigned_mass r xs nd (fun _ ↦ 0) n k t [] legal.1 legal.2,
    ← preassigned_reference_mass r xs nd (fun _ ↦ 0) n k t [] legal.1 legal.2] at h
  unfold chance
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [rs_cast, noises, noise_total, eq]
  exact_mod_cast h

theorem first_valid (xs : List Nat) (nd : xs.Nodup) (n : Nat) (π : Policy)
    (r : Nat → Bool) (e : Adaptive.Env) :
    (first xs n π r e).length ≤ n ∧ (first xs n π r e).Nodup ∧ first xs n π r e ⊆ xs := by
  have h := execute_exact_once π r e [] xs nd
  have sub : (first xs n π r e).Sublist (processed (Adaptive.play xs π r e)) :=
    (List.take_sublist _ _).trans (Stable.probes_sublist _)
  refine ⟨by simp [first], h.1.sublist sub, ?_⟩
  intro j hj
  exact (h.2 j).mp (sub.subset hj)

end C12.Probe
