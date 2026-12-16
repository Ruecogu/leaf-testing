import LeafTesting.Probing.EtaReal
import LeafTesting.Probing.ProbeMean
import LeafTesting.Probing.ProbeCompare
import LeafTesting.Probing.ProbeIntegral

open MeasureTheory
noncomputable section
namespace C12.Probe
open Protocol C12.Matrix Adaptive
variable {I : Type} [Fintype I]

structure Prior (I : Type) [Fintype I] where
  weight : I → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  normalized : ∑ i, weight i = 1

theorem fixed_policy (p : Prior I) (r : I → Nat → Bool) (xs : List Nat) (nd : xs.Nodup)
    (n k : Nat) (hk : 0 < k) (π : Policy) (b : ℝ)
    (cap : ∀ u : List Nat, u.length ≤ n → u.Nodup → u ⊆ xs → score p.weight r k u ≤ b) :
    ∑ i, p.weight i * chance xs n k π (r i) (r i) ≤ (4:ℝ)^(k-1)*b := by
  let z := fun _ : Nat ↦ false
  have ref := reference_mean (noises xs) (ne xs) p.weight
    (fun i e ↦ (indicator (r i) k (first xs n π z e) : ℝ)) b (by
      intro e
      obtain ⟨l,d,s⟩ := first_valid xs nd n π z e
      exact cap _ l d s)
  calc
    _ ≤ ∑ i, (4:ℝ)^(k-1)*(p.weight i * chance xs n k π (r i) z) := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (compare_row xs nd n k hk π (r i)) (p.nonneg i)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left ref (by positivity)

/-- The maximizing list is common to all policies and all coin laws. -/
theorem lem_probe (p : Prior I) (r : I → Nat → Bool) (xs : List Nat) (nd : xs.Nodup)
    (n k : Nat) (hk : 1 ≤ k) (_kn : k ≤ n) (_nt : n ≤ xs.length) :
    ∃ s : List Nat, s.length ≤ n ∧ s.Nodup ∧ s ⊆ xs ∧
      (∀ u : List Nat, u.length ≤ n → u.Nodup → u ⊆ xs →
        score p.weight r k u ≤ score p.weight r k s) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (π : Ω → Policy), DecisionFibers (fun q ↦ MeasurableSet {ω | q ω}) π →
        let P := mix (noises xs) μ
        IsProbabilityMeasure P ∧
        (∑ i, p.weight i * P.real (event xs n k π (r i))) ≤ (4:ℝ)^(k-1)*score p.weight r k s ∧
        (4:ℝ)^(k-1)*score p.weight r k s ≤ (4:ℝ)^k*score p.weight r k s := by
  obtain ⟨s,l,d,h,cap⟩ := eta_exists p.weight r xs n k
  refine ⟨s,l,d,h,cap,?_⟩
  intro Ω _ μ _ π meas
  refine ⟨mix_prob _ (ne xs) μ,?_,?_⟩
  · have aux := fun i ↦ probe_integral μ xs n k π meas (r i)
    simp only [(fun i ↦ (aux i).2)]
    exact prob_mean μ p.weight (fun i ω ↦ chance xs n k (π ω) (r i) (r i)) _
      (fun i ↦ (aux i).1) (fun ω ↦ fixed_policy p r xs nd n k hk (π ω) _ cap)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
      (Finset.sum_nonneg (fun i _ ↦ mul_nonneg (p.nonneg i) (Nat.cast_nonneg _)))


open Sampling

private theorem all_prod (xs : List Nat) (f : Nat → Bool) :
    (if xs.all f then 1 else 0 : Nat) = (xs.map (fun j ↦ if f j then 1 else 0)).prod := by
  induction xs with
  | nil => rfl
  | cons j xs ih => cases e : f j <;> simp [e,← ih]

private theorem div_prod (xs : List Nat) (g : Nat → Nat) :
    ((xs.map g).prod : ℝ) / 4^xs.length = (xs.map (fun j ↦ (g j : ℝ)/4)).prod := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [List.map_cons,List.prod_cons,Nat.cast_mul,List.length_cons,pow_succ',
      List.map_cons,List.prod_cons,← ih,div_mul_div_comm]

/-- Every coordinate label event and any private event factor across the preassigned table. -/
theorem label_law {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (xs : List Nat) (nd : xs.Nodup) (r : Nat → Bool) (B : Nat → Bool → Bool)
    (E : Set Ω) (he : MeasurableSet E) :
    (mix (noises xs) μ).real {z | (∀ j ∈ xs, B j (Loss.label (r j) (z.sample j)) = true) ∧
      z.coin ∈ E} =
      (xs.map (fun j ↦ (sumFour (fun u ↦ if B j (Loss.label (r j) u) then 1 else 0) : ℝ)/4)).prod *
        μ.real E := by
  let f := fun e : Env ↦ xs.all (fun j ↦ B j (Loss.label (r j) (e j)))
  have a := mix_rect _ (ne xs) μ f E he
  have w : total (noises xs) (fun s ↦ if f s then 1 else 0) =
      (xs.map (fun j ↦ sumFour (fun u ↦ if B j (Loss.label (r j) u) then 1 else 0))).prod := by
    simp only [f,all_prod]
    exact noise_prod xs _ (fun j u ↦ if B j (Loss.label (r j) u) then 1 else 0) nd
  rw [w,noises,noise_length,Nat.cast_pow,Nat.cast_ofNat,div_prod] at a
  simpa only [f,List.all_eq_true,noises] using a

theorem label_rate (r : Bool) :
    (sumFour (fun u ↦ if Loss.label r u then 1 else 0) : ℝ)/4 =
      1/4 + 3/4*(if r then (1:ℝ) else 0) := by
  cases r <;> norm_num [sumFour,Loss.label]

end C12.Probe
