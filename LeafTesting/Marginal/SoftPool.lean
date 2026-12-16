import LeafTesting.Marginal.MarginalValue
namespace C12.Marginal
open C12.Matrix Params Indexed Protocol Adaptive

private theorem sum_soft (l : List Nat) (f : Nat → ℝ) (g : Nat → Nat) (m R : ℝ)
    (each : ∀ i, m*R ≤ f i * R + m * g i) :
    l.length * (m*R) ≤ rs l f * R + m * (weighted l (fun _ ↦ 1) g : ℝ) := by
  induction l with
  | nil => simp [rs,weighted]
  | cons i l ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,rs,weighted,List.map_cons,
      List.sum_cons,Nat.one_mul] at ih ⊢
    linarith only [each i,ih]

theorem soft_pool {N k n T : Nat} (p : Ready N k n) (π : Policy) (r : Nat → Nat → Bool)
    (tail : ∀ s : List Nat, s.length ≤ n → s.Nodup → s ⊆ List.range T →
      4^(2*k)*rowTail (rows N) (fun _ => 1) r k s ≤ N^5) :
    ((rows N).length:ℝ)*(127/128*((margin n:ℝ)/2)) ≤ rs (rows N) (fun i =>
      Elim.excess (List.range T) π (r i) + (margin n:ℝ)/2*
        (if 2*hits (r i) (List.range T) < n then (1:ℝ) else 0)) := by
  let xs := List.range T
  let a : Env := fun _ ↦ 0
  let R := 4^xs.length
  let m := (margin n:ℝ)/2
  let cap := N^5 / 4^(2*k)
  let g := fun i ↦ productSum xs a (bad xs π (r i) n k)
  let f := fun i ↦ Elim.excess xs π (r i) + m *
    (if 2*hits (r i) xs < n then (1:ℝ) else 0)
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
  have tr := tail_ratio N k (N^5) cap R (by have := p.large; omega) p.hk p.hi
    (Nat.mul_div_le _ _)
  rw [Nat.mul_comm R (N^5)] at tr
  have rp : 0 < R := Nat.pow_pos (by decide)
  have budget : 128 * weighted (rows N) (fun _ ↦ 1) g ≤ (rows N).length * R := by
    have eqn : (rows N).length = N^5 := indices_length _
    rw [eqn]
    have pos := Nat.mul_pos (Nat.pow_pos (n := 5) (show 0 < N by have := p.large; omega)) rp
    omega
  have Rp : (0:ℝ) < R := by exact_mod_cast rp
  have mp : 0 ≤ m := by unfold m; positivity
  have each (i : Nat) : m*R ≤ f i*R + m*g i := by
    unfold f
    split
    next =>
      have nonneg : 0 ≤ Elim.excess xs π (r i) := (Star.excess_bounds T π (r i)).1
      linarith only [mul_nonneg nonneg Rp.le, mul_nonneg mp (Nat.cast_nonneg (α := ℝ) (g i))]
    next h =>
      have u := per_row xs a π (r i) nd n k (margin n) p.hk
        (count_margin p.hk p.size (Nat.le_of_not_gt h))
      have v := (Nat.cast_le (α := ℝ)).mpr u
      push_cast at v
      have den : (R : ℝ) = 4^xs.length := by unfold R; push_cast; rfl
      rw [mul_zero, add_zero,Elim.excess,← den, div_mul_cancel₀ _ Rp.ne']
      unfold m g
      rw [den]
      unfold a at *
      linarith only [v]
  have sum := sum_soft (rows N) f g m R each
  have cb := (Nat.cast_le (α := ℝ)).mpr budget
  push_cast at cb
  change ((rows N).length:ℝ)*(127/128*m) ≤ rs (rows N) f
  apply le_of_mul_le_mul_right _ Rp
  linarith only [sum,mul_le_mul_of_nonneg_left cb mp]

end C12.Marginal
