import LeafTesting.Pointwise.ZeroMean
import LeafTesting.LowerBound.RealRate
namespace C12.Elim
open Protocol Adaptive
noncomputable def excess (xs : List Nat) (π : Policy) (r : Rule) : ℝ :=
  ((productSum xs (fun _ => 0) (fun e => Trace.learner r e (play xs π r e)):ℝ) -
    productSum xs (fun _ => 0) (fun e => Trace.comparator r e xs)) / 4^xs.length

theorem mean_bound (xs : List Nat) (π : Policy) (r : Rule) (nd : xs.Nodup)
    (b z : Nat) (hb : ∀ e, Counts.bCount r (play xs π r e) ≤ b)
    (hz : ∀ e, zeros (play xs π r e) ≤ z) :
    excess xs π r ≤ b + 2/3*(z:ℝ) := by
  let a : Env := fun _ => 0
  have u := Adaptive.mono xs a _ (fun _ => b) hb
  have v := Adaptive.mono xs a _ (fun _ => z) hz
  rw [productSum_constant] at u v
  have e := zero_mean xs a π r nd
  unfold excess
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 4^xs.length)).mpr
  unfold a at *
  have l : 3 * productSum xs (fun _ => 0) (fun e => Trace.learner r e (play xs π r e)) ≤
      3 * productSum xs (fun _ => 0) (fun e => Trace.comparator r e xs) +
      3 * (4^xs.length*b) + 2 * (4^xs.length*z) := by
    rw [e]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ u) _) (Nat.mul_le_mul_left _ v)
  have w := (Nat.cast_le (α := ℝ)).mpr l
  push_cast at w
  linarith only [w]

theorem skip_bound (r g : Rule) (h : History)
    (miss : ∀ p, Observation.skip p ∈ h → r p = true → g p = true) :
    Counts.bCount r h ≤ ((processed h).filter g).length := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons o h ih =>
    specialize ih (fun p hp => miss p (by simp [hp]))
    cases o with
    | probe p y => cases hp : g p <;> simp [Counts.bCount,processed,hp] <;> omega
    | skip p =>
      specialize miss p (by simp)
      cases hr : r p <;> cases hg : g p <;> simp_all [Counts.bCount,processed] <;> omega
end C12.Elim
