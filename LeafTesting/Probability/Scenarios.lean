import LeafTesting.Probability.PrivateMean
import LeafTesting.Probability.Joint

namespace C12.Matrix
open Sampling Adaptive

abbrev Scenario := List Nat × Env

def scenarios (T : Nat) : List Scenario :=
  paired (draws (cols T) T) (noiseList (List.range T) (fun _ ↦ 0))

private theorem pair_total (xs : List (List Nat)) (es : List Env) (f : List Nat → Env → Nat) :
    total (paired xs es) (fun s ↦ f s.1 s.2) = total xs (fun l ↦ total es (f l)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [total, paired, List.map_map, Function.comp_def] at ih ⊢
    exact ih

theorem scen_length (T : Nat) : ((scenarios T).length : ℝ) = volume T := by
  have a := pair_total (draws (cols T) T) (noiseList (List.range T) (fun _ ↦ 0)) (fun _ _ ↦ 1)
  simp only [total_const, Nat.mul_one, noise_length, List.length_range, draws_length, cols,
    indices_length] at a
  unfold scenarios volume
  rw [a]
  push_cast
  rfl

theorem scen_total (T : Nat) (f : List Nat → Env → Nat) :
    total (scenarios T) (fun s ↦ f s.1 s.2) = sampleSum T f := by
  unfold scenarios sampleSum
  rw [pair_total]
  simp only [noise_total]

noncomputable def cylinder {T : Nat} (ht : start ≤ T) (h : H)
    (B : Nat → X × Bool → Bool) (s : Scenario) :=
  (List.range T).all (fun j ↦ B j (pairAt ht h (atPos s.1 j) (s.2 j)))

private theorem indicator_prod (xs : List Nat) (p : Nat → Bool) :
    (if xs.all p then 1 else 0 : Nat) = (xs.map (fun j ↦ if p j then 1 else 0)).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [e, ← ih]

theorem scen_event (T : Nat) (ht : start ≤ T) (h : H) (B : Nat → X × Bool → Bool) :
    (total (scenarios T) (fun s ↦ if cylinder ht h B s then 1 else 0) : ℝ) /
      ((scenarios T).length : ℝ) = jointP T ht h B := by
  rw [scen_length]
  unfold cylinder scenarios jointP
  rw [pair_total _ _ (fun l e ↦ if (List.range T).all
    (fun j ↦ B j (pairAt ht h (atPos l j) (e j))) then 1 else 0)]
  simp only [indicator_prod]

end C12.Matrix
