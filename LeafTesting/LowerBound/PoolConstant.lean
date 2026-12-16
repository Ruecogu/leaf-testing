import LeafTesting.LowerBound.GoodList
namespace C12.Params
open Adaptive Protocol Indexed

theorem half_gain {S : Type} (samples : List S) (v : S → Nat) (ok : S → Bool)
    (W R m : Nat) (gain : S → Nat)
    (half : weighted samples v (fun _ ↦ 1) ≤ 2*weighted samples v (fun x ↦ if ok x then 1 else 0))
    (each : ∀ x ∈ samples, ok x = true → 127*(W*R) * m ≤ 128*gain x) :
    127*m*(weighted samples v (fun _ ↦ 1)*R)*W ≤ 128*2*weighted samples v gain := by
  have h := weighted_mono samples v
    (fun x ↦ 127*(W*R)*m*(if ok x then 1 else 0)) (fun x ↦ 128*gain x) (by
      intro x hx
      split
      next e => simpa using each x hx e
      next => simp)
  rw [weighted_scale, weighted_scale] at h
  calc
    _ = 127*(W*R)*m*weighted samples v (fun _ ↦ 1) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ half
    _ = 2*(127*(W*R)*m*weighted samples v (fun x ↦ if ok x then 1 else 0)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 2 h
    _ = _ := by ac_rfl

/-- Conditional on good input mass and row combinatorics. No target depends on a sample. -/
theorem finite_pool_constant {I X U Coin : Type} {T k n : Nat} (p : Ready T k n)
    (is : List I) (w : I → Nat) (pos : 0 < weighted is w (fun _ ↦ 1))
    (samples : List (X × Coin)) (v : X × Coin → Nat)
    (vp : 0 < weighted samples v (fun _ ↦ 1))
    (coords : List Nat) (nd : coords.Nodup) (len : coords.length = T) (a : Env)
    (inputs : X → Nat → U) (hyp : I → U → Bool) (rule : X → Coin → Policy)
    (good : X → Bool)
    (half : weighted samples v (fun _ ↦ 1) ≤
      2*weighted samples v (fun x ↦ if good x.1 then 1 else 0))
    (marks : ∀ x ∈ samples, good x.1 = true → ∀ i ∈ is,
      T*k ≤ 1024*(hits (hyp i ∘ inputs x.1) coords)^2)
    (tail : ∀ x ∈ samples, good x.1 = true → ∀ s : List Nat,
      s.length ≤ n → s.Nodup → s ⊆ coords →
      4^(2*k)*rowTail is w (fun i ↦ hyp i ∘ inputs x.1) k s ≤ weighted is w (fun _ ↦ 1)) :
    let V := weighted samples v (fun _ ↦ 1)*4^T
    0 < V ∧ ∃ i ∈ is, 0 < w i ∧ Excess 16384 T k V
      (weighted samples v (fun x ↦ productSum coords a
        (fun e ↦ Trace.comparator (hyp i ∘ inputs x.1) e coords)))
      (weighted samples v (fun x ↦ productSum coords a
        (fun e ↦ Trace.learner (hyp i ∘ inputs x.1) e
          (play coords (rule x.1 x.2) (hyp i ∘ inputs x.1) e)))) := by
  let W := weighted is w (fun _ ↦ 1)
  let d := fun x ↦ if good x then margin n else 0
  let cap := fun x ↦ if good x then W / 4^(2*k) else W
  have unif : ∀ x ∈ samples, ∀ i ∈ is,
      d x.1 ≤ min (2 * (hits (hyp i ∘ inputs x.1) coords - (k-1))) (n - (k-1)) := by
    intro x hx i hi
    unfold d
    split
    next e => exact p.marks (marks x hx e i hi)
    next => exact Nat.zero_le _
  obtain ⟨i,hi,wi,b⟩ := common_target is w samples v coords nd a inputs hyp rule n k p.hk
    d cap pos unif (by
      intro x hx s l ns sub
      unfold cap
      split
      next e =>
        apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
        rw [Nat.mul_comm]
        exact tail x hx e s l ns sub
      next =>
        apply weighted_mono
        intro j _
        simp only [indicator]
        split <;> decide)
  rw [weighted_scale, weighted_scale, len] at b
  refine ⟨Nat.mul_pos vp (Nat.pow_pos (by decide)),i,hi,wi,
    excess_of_gain (c := 2) pos p.fu ?_ b⟩
  apply half_gain samples v (fun x ↦ good x.1) W (4^T) (margin n) _ half
  intro x _ hx
  have ht := p.large
  have r := tail_ratio T k W (W/4^(2*k)) (4^T) (by omega) p.hk p.hi (Nat.mul_div_le W _)
  simp only [d,cap,hx,↓reduceIte]
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul_right (margin n) r

end C12.Params
