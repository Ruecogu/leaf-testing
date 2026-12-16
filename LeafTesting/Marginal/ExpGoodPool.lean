import LeafTesting.Marginal.BadList
import LeafTesting.Marginal.SoftPool
namespace C12.Marginal
open C12.Matrix Params Indexed Protocol Adaptive

private theorem sum_good (l : List Nat) (f : Nat → ℝ) (g : Nat → Nat) (m R : ℝ)
    (each : ∀ i ∈ l, m*R ≤ f i * R + m * g i) :
    l.length * (m*R) ≤ rs l f * R + m * (weighted l (fun _ ↦ 1) g : ℝ) := by
  induction l with
  | nil => simp [rs,weighted]
  | cons i l ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,rs,weighted,List.map_cons,
      List.sum_cons,Nat.one_mul] at ih ⊢
    linarith only [each i (by simp),ih (fun j e ↦ each j (by simp [e]))]

theorem good_pool {N k n T : Nat} (p : Ready N k n) (π : Policy) (r : Nat → Nat → Bool)
    (good : ∀ i ∈ rows N, n ≤ 2*hits (r i) (List.range T))
    (tail : ∀ s : List Nat, s.length ≤ n → s.Nodup → s ⊆ List.range T →
      4^(2*k)*rowTail (rows N) (fun _ => 1) r k s ≤ N^5) :
    ((rows N).length:ℝ)*((1-1/(N:ℝ))*((margin n:ℝ)/2)) ≤ rs (rows N) (fun i =>
      Elim.excess (List.range T) π (r i)) := by
  let xs := List.range T
  let a : Env := fun _ ↦ 0
  let R := 4^xs.length
  let m := (margin n:ℝ)/2
  let cap := N^5 / 4^(2*k)
  let g := fun i ↦ productSum xs a (bad xs π (r i) n k)
  let f := fun i ↦ Elim.excess xs π (r i)
  have nd : xs.Nodup := List.nodup_range
  have legal := compile_legal π xs.length [] xs [] xs nd (by simp) (by simp)
  have b := indexed_tree_bound_on_pool (rows N) (fun _ ↦ 1) r xs nd a n k cap
    (compile π xs.length [] xs) legal.1 legal.2 p.hk (by
      intro s sl sn sub
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
      rw [Nat.mul_comm]
      exact tail s sl sn sub)
  have eq (i : Nat) (e : Env) := Audit.horizon_prefix xs (r i) e
    (compile π xs.length [] xs) n legal.1 legal.2
  have bh : weighted (rows N) (fun _ ↦ 1) g ≤ 4^(k-1)*(cap*R) := by
    unfold g bad
    simpa only [probes,play,execute_tree_agree,eq,R] using b
  have rp : 0 < R := Nat.pow_pos (by decide)
  have budget : N * weighted (rows N) (fun _ ↦ 1) g ≤ (rows N).length * R := by
    have fac : N * 4^(k-1) ≤ 4^(2*k) :=
      (Nat.mul_le_mul_right _ p.hi).trans (by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega))
    rw [show (rows N).length = N^5 from indices_length _]
    refine (Nat.mul_le_mul_left N bh).trans ?_
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right R ((Nat.mul_le_mul_right cap fac).trans (Nat.mul_div_le _ _))
  have Rp : (0:ℝ) < R := by exact_mod_cast rp
  have mp : 0 ≤ m := by unfold m; positivity
  have each (i : Nat) (hi : i ∈ rows N) : m*R ≤ f i*R + m*g i := by
      unfold f
      have u := per_row xs a π (r i) nd n k (margin n) p.hk
        (count_margin p.hk p.size (good i hi))
      have v := (Nat.cast_le (α := ℝ)).mpr u
      push_cast at v
      have den : (R : ℝ) = 4^xs.length := by unfold R; push_cast; rfl
      rw [Elim.excess,← den, div_mul_cancel₀ _ Rp.ne']
      unfold m g
      rw [den]
      unfold a at *
      linarith only [v]
  have sum := sum_good (rows N) f g m R each
  have cb := (Nat.cast_le (α := ℝ)).mpr budget
  push_cast at cb
  change ((rows N).length:ℝ)*((1-1/(N:ℝ))*m) ≤ rs (rows N) f
  have pos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := p.large; omega)
  apply le_of_mul_le_mul_right _ Rp
  have d := (le_div_iff₀ pos).mpr ((mul_comm _ _).trans_le cb)
  simp only [div_eq_mul_inv] at d ⊢
  linarith only [sum,mul_le_mul_of_nonneg_left d mp]

end C12.Marginal
