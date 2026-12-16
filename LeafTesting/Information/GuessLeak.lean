import LeafTesting.Information.LeakEvent

namespace C12.Probe
noncomputable section
variable {I S U : Type} [Fintype I] [Fintype S] [Fintype U]

/-- Joint mass of the hidden row and the guess target. Sampling the output
from K conditionally on the row imposes the Markov condition. -/
structure Guess (p : Prior I) (U : Type) [Fintype U] where
  w : I → U → ℝ
  nn : ∀ i u, 0 ≤ w i u
  row : ∀ i, ∑ u, w i u = p.weight i

variable {p : Prior I}
def before [Nonempty U] (g : Guess p U) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun u ↦ ∑ i, g.w i u)

def after (K : I → S → ℝ) (g : Guess p U) (guess : S → U) : ℝ :=
  ∑ s, ∑ i, g.w i (guess s) * K i s

theorem before_pos [Nonempty U] (g : Guess p U) : 0 < before g := by
  by_contra! h
  have t : (∑ u, ∑ i, g.w i u) ≤ 0 := Finset.sum_nonpos (fun u hu ↦
    (Finset.le_sup' (fun v ↦ ∑ i, g.w i v) hu).trans h)
  rw [Finset.sum_comm] at t
  simp only [g.row,p.normalized] at t
  linarith

theorem guess_upper (K : I → S → ℝ) (nn : ∀ i s, 0 ≤ K i s) [Nonempty U]
    (g : Guess p U) (guess : S → U) : after K g guess / before g ≤ expLeak p K := by
  apply (div_le_iff₀ (before_pos g)).mpr
  unfold expLeak after
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s _
  let m := (positiveRows p).sup' (rows_nonempty p) (fun i ↦ K i s)
  obtain ⟨j,hj⟩ := rows_nonempty p
  have pos : 0 ≤ m := (nn j s).trans (Finset.le_sup' (fun i ↦ K i s) hj)
  have cap : (∑ i, g.w i (guess s)) ≤ before g :=
    Finset.le_sup' (fun u ↦ ∑ i, g.w i u) (Finset.mem_univ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cap pos)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases (p.nonneg i).eq_or_lt with h|h
  · have a : g.w i (guess s) ≤ p.weight i := (g.row i) ▸
      Finset.single_le_sum (fun u _ ↦ g.nn i u) (Finset.mem_univ _)
    rw [le_antisymm (a.trans h.ge) (g.nn _ _),zero_mul,mul_zero]
  · have hi : i ∈ positiveRows p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j ↦ K j s) hi) (g.nn _ _)

theorem realize_leak (p : Prior I) (K : I → S → ℝ) (nn : ∀ i s, 0 ≤ K i s) :
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (g : Guess p U) (guess : S → U),
      after K g guess / before g = expLeak p K := by
  classical
  obtain ⟨j,hj,least⟩ := (positiveRows p).exists_min_image p.weight (rows_nonempty p)
  let c := p.weight j
  have cp : 0 < c := (Finset.mem_filter.mp hj).2
  obtain ⟨n,hn⟩ := exists_nat_gt (1/c)
  have np : 0 < (n:ℝ) := (one_div_pos.mpr cp).trans hn
  have nc := (div_lt_iff₀ cp).mp hn
  let a := fun i ↦ min c (p.weight i)
  let b := fun i ↦ (p.weight i - a i) / n
  let f := fun i ↦ fun t : Option (Fin n) ↦ match t with
    | none => a i
    | some _ => b i
  have total (i) : (∑ t, f i t) = p.weight i := by
    rw [Fintype.sum_option]
    simp [f,b]
    field_simp
    ring
  have ub (i) (t) : f i t ≤ c := by
    cases t with
    | none => exact min_le_left _ _
    | some _ =>
      have pr : p.weight i ≤ 1 := (Finset.single_le_sum (fun j _ ↦ p.nonneg j)
        (Finset.mem_univ i)).trans_eq p.normalized
      have ax : 0 ≤ a i := le_min cp.le (p.nonneg i)
      exact (div_le_iff₀ np).mpr (by linarith)
  let U := I × Option (Fin n)
  have nonempty : Nonempty U := ⟨j,none⟩
  let g : Guess p U := {
    w := fun i u ↦ if i = u.1 then f i u.2 else 0
    nn := by
      intro i u
      split
      · cases u.2 with
        | none => exact le_min cp.le (p.nonneg i)
        | some _ => exact div_nonneg (sub_nonneg.mpr (min_le_right _ _)) np.le
      · exact le_rfl
    row := by
      intro i
      simp [U,Fintype.sum_prod_type,total,Finset.sum_ite_irrel] }
  have cap : before g ≤ c := by
    apply Finset.sup'_le
    rintro ⟨i,t⟩ _
    simpa [g] using ub i t
  have win (s : S) := (positiveRows p).exists_max_image (fun i ↦ K i s) (rows_nonempty p)
  let r := fun s ↦ Classical.choose (win s)
  let guess := fun s ↦ ((r s,none) : U)
  refine ⟨U,inferInstance,nonempty,g,guess,le_antisymm (guess_upper K nn g guess) ?_⟩
  apply (le_div_iff₀ (before_pos g)).mpr
  unfold expLeak after
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s _
  have hw := Classical.choose_spec (win s)
  have hm : (positiveRows p).sup' (rows_nonempty p) (fun i ↦ K i s) ≤ K (r s) s :=
    Finset.sup'_le _ _ hw.2
  have e : a (r s) = c := min_eq_left (least _ hw.1)
  refine (mul_le_mul hm cap (before_pos g).le (nn _ _)).trans ?_
  simp [g,guess,f,e,mul_comm]

/-- Finite guessing gain, with the output-dependent decoder optimized jointly
with the finite guess alphabet and its joint law with the row. -/
def gains (p : Prior I) (K : I → S → ℝ) : Set ℝ :=
  {v | ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (g : Guess p U) (guess : S → U),
      after K g guess / before g = v}

theorem operational_leak (p : Prior I) (K : I → S → ℝ) (nn : ∀ i s, 0 ≤ K i s) :
    IsGreatest (gains p K) (expLeak p K) ∧ sSup (gains p K) = expLeak p K := by
  have h : IsGreatest (gains p K) (expLeak p K) := by
    refine ⟨realize_leak p K nn,?_⟩
    rintro _ ⟨U,fi,ne,g,guess,rfl⟩
    exact guess_upper K nn g guess
  exact ⟨h,h.csSup_eq⟩

end
end C12.Probe
