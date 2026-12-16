import LeafTesting.Information.AuxCoins
namespace C12.Probe
def deltaRange (k : ℕ) (ρ : ℝ) : Set ℝ :=
  {δ | ∃ q : ℝ, 4^k*ρ < q ∧ q ≤ 1 ∧ 0 < binaryHockey k q ρ ∧ δ = 1-q}

theorem delta_interval (k : ℕ) (ρ : ℝ) :
    deltaRange k ρ = Set.Ico 0 (1-4^k*ρ) := by
  ext δ
  constructor
  · rintro ⟨q,hq,h,_,rfl⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨a,b⟩
    have h : 4^k*ρ < 1-δ := by linarith
    exact ⟨1-δ,h,by linarith,(binary_positive k _ _ h).2,by ring⟩

theorem delta_sup (k : ℕ) (ρ : ℝ) (h : 4^k*ρ < 1) :
    sSup (deltaRange k ρ) = 1-4^k*ρ := by
  rw [delta_interval,csSup_Ico (by linarith)]

theorem finite_fano {I S : Type} [Fintype I] [Fintype S] (p : Prior I) (k : ℕ)
    (K : I → S → ℝ) (R : S → ℝ) (E : I → S → Bool)
    (hz : ∀ i, hockey k (K i) R = 0) :
    let ρ := successMass p (fun _ => R) E
    let f := 1-successMass p K E
    (∀ δ ∈ deltaRange k ρ, δ ≤ f) ∧
    (4^k*ρ < 1 → sSup (deltaRange k ρ) ≤ f) ∧
    (ρ = 0 → 1 ≤ f) ∧ 1-4^k*ρ ≤ f := by
  intro ρ f
  have dom (i : I) (s : S) : K i s ≤ 4^k*R s := by
    have h := Finset.single_le_sum (f := fun t => max (K i t - 4^k*R t) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ s)
    exact sub_nonpos.mp ((le_max_left _ _).trans (h.trans (hz i).le))
  have bound : 1-4^k*ρ ≤ f := failure_bound p k K R (fun i _ => dom i) E
  have each : ∀ δ ∈ deltaRange k ρ, δ ≤ f := by
    rw [delta_interval]
    exact fun _ h => h.2.le.trans bound
  have sup (h : 4^k*ρ < 1) : sSup (deltaRange k ρ) ≤ f := by
    apply csSup_le _ each
    rw [delta_interval]
    exact ⟨0,le_rfl,by linarith⟩
  refine ⟨each,sup,fun z => by simpa [z] using bound,?_⟩
  by_cases h : 4^k*ρ < 1
  · rw [← delta_sup k ρ h]
    exact sup h
  exact bound
end C12.Probe
