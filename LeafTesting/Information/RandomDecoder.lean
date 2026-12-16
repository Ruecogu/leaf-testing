import LeafTesting.Information.GuessLeak
namespace C12.Probe
open scoped Classical
noncomputable section
variable {I S U : Type} [Fintype I] [Fintype S] [Fintype U] [Nonempty U]
variable {p : Prior I}

def randomAfter (K : I → S → ℝ) (g : Guess p U) (D : S → U → ℝ) : ℝ :=
  ∑ s, ∑ u, D s u * ∑ i, g.w i u * K i s

theorem deterministic_best (K : I → S → ℝ) (g : Guess p U) (D : S → U → ℝ)
    (nn : ∀ s u, 0 ≤ D s u) (norm : ∀ s, ∑ u, D s u = 1) :
    ∃ d : S → U, randomAfter K g D ≤ after K g d := by
  let v := fun s u ↦ ∑ i, g.w i u * K i s
  have e (s : S) := Finset.univ.exists_max_image (v s) Finset.univ_nonempty
  let d := fun s ↦ Classical.choose (e s)
  refine ⟨d,Finset.sum_le_sum ?_⟩
  intro s _
  calc
    _ ≤ ∑ u, D s u * v s (d s) := Finset.sum_le_sum (fun u hu ↦
      mul_le_mul_of_nonneg_left ((Classical.choose_spec (e s)).2 u hu) (nn s u))
    _ = _ := by rw [← Finset.sum_mul,norm,one_mul]

def allGains (p : Prior I) (K : I → S → ℝ) : Set ℝ :=
  {x | ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (g : Guess p U) (D : S → U → ℝ),
    (∀ s u, 0 ≤ D s u) ∧ (∀ s, ∑ u, D s u = 1) ∧ randomAfter K g D / before g = x}

theorem random_operational (p : Prior I) (K : I → S → ℝ) (nn : ∀ i s, 0 ≤ K i s) :
    IsGreatest (allGains p K) (expLeak p K) ∧ sSup (allGains p K) = expLeak p K := by
  have h : IsGreatest (allGains p K) (expLeak p K) := by
    constructor
    · obtain ⟨V,fi,ne,g,d,q⟩ := (operational_leak p K nn).1.1
      refine ⟨V,fi,ne,g,fun s u ↦ if u = d s then 1 else 0,?_,?_,?_⟩
      · intro s u; dsimp only; split <;> norm_num
      · intro s; simp
      · simpa [randomAfter,after] using q
    · rintro _ ⟨V,fi,ne,g,D,hN,hP,rfl⟩
      obtain ⟨d,b⟩ := deterministic_best K g D hN hP
      exact (div_le_div_of_nonneg_right b (before_pos g).le).trans (guess_upper K nn g d)
  exact ⟨h,h.csSup_eq⟩
end
end C12.Probe
