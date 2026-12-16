import LeafTesting.Pointwise.Survival
import LeafTesting.Pointwise.ElimBound
import LeafTesting.Pointwise.Groups
import Mathlib.Tactic.FieldSimp
namespace C12.Elim
open Protocol Adaptive

theorem prop_few {α : Type} [DecidableEq α] (xs : List Nat) (nd : xs.Nodup)
    (x : Nat → α) (m : Nat) (hm : 1 ≤ m) (hl : m ≤ xs.length) :
    ∃ π : Policy, ∀ h : α → Bool,
    ((xs.map x).toFinset.filter (fun i => h i = true)).card ≤ m →
    excess xs π (h ∘ x) ≤ 5/3 * Real.sqrt ((m:ℝ)*xs.length) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have tp : 0 < (xs.length:ℝ) := by exact_mod_cast hm.trans hl
  let s := Real.sqrt ((xs.length:ℝ)/m)
  have sp : 0 < s := by unfold s; positivity
  let F := frequent xs x s
  let test := fun i p => decide (x p = i)
  let cs := F.toList.map test
  refine ⟨policy cs,?_⟩
  intro h cap
  let g := fun p => h (x p) && decide (x p ∉ F)
  have hb (e : Env) : Counts.bCount (h ∘ x) (play xs (policy cs) (h ∘ x) e) ≤
      (xs.filter g).length := by
    have perm := execute_processes_all (policy cs) (h ∘ x) e xs.length [] xs le_rfl
    refine le_trans (skip_bound _ g _ ?_) (perm.filter g).length_eq.le
    intro p skip yes
    change h (x p) = true at yes
    have no : x p ∉ F := by
      intro mem
      have sub : ∀ j, test (x p) j = true → (h ∘ x) j = true := by
        intro j hj
        simpa [Function.comp_apply,of_decide_eq_true hj] using yes
      have z := (survival xs cs (h ∘ x) e).2.2 (test (x p))
        (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr mem,rfl⟩) sub p skip
      simp [test] at z
    simp [g,yes,no]
  have hz (e : Env) := (survival xs cs (h ∘ x) e).1
  refine (mean_bound xs _ _ nd _ _ hb hz).trans ?_
  obtain ⟨f,b⟩ := groups xs x h s sp
  have small : ((xs.filter g).length:ℝ) ≤ m*s :=
    b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) sp.le)
  have eq : (m:ℝ)*s^2 = xs.length := by
    unfold s
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have big : (cs.length:ℝ) ≤ m*s := by
    apply le_of_mul_le_mul_right _ sp
    rw [mul_assoc,← pow_two,eq]
    simpa [cs,F] using f
  have rate : Real.sqrt ((m:ℝ)*xs.length) = m*s := by
    rw [← Real.sqrt_sq (show 0 ≤ (m:ℝ)*s by positivity)]
    congr 1
    rw [mul_pow,pow_two, mul_assoc,eq]
  rw [rate]
  linarith only [small,big]
end C12.Elim
