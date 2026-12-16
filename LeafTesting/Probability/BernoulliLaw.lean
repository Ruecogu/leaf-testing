import LeafTesting.LowerBound.BernoulliMean
import LeafTesting.LowerBound.PoolLaw
/- Specialize Experiment, Conditional, RealIID, Scenarios and PoolLaw to the
   positive-mass witness. The input measure and noise draws are unchanged. -/
open MeasureTheory
noncomputable section
namespace C12.Matrix.Ber
open Sampling Adaptive Protocol
def pairAt {T : Nat} (ht : start ≤ T) (h : H) (c : Nat) (u : Fin 4) : X × Bool :=
  (point ht c, Loss.label (predict h (point ht c)) u)

def oneP (T : Nat) (ht : start ≤ T) (h : H) (B : X × Bool → Bool) : ℝ :=
  (total (cols T) (fun c ↦ sumFour (fun u ↦ if B (pairAt ht h c u) then 1 else 0)) : ℝ) /
    ((T:ℝ)^3*4)

def jointP (T : Nat) (ht : start ≤ T) (h : H) (B : Nat → X × Bool → Bool) : ℝ :=
  (total (draws (cols T) T) (fun l ↦ total (noiseList (List.range T) (fun _ ↦ 0))
    (fun e ↦ ((List.range T).map (fun j ↦ if B j (pairAt ht h (atPos l j) (e j))
      then 1 else 0)).prod)) : ℝ) / volume T

private theorem scaled_event (T : Nat) (ht : start ≤ T) (h : H)
    (B : X → Bool) (A : X × Bool → Bool) (a : Nat)
    (ha : ∀ y : X, sumFour (fun u ↦ if A (y, Loss.label (predict h y) u) then 1 else 0) =
      a * (if B y then 1 else 0)) :
    oneP T ht h A = (a:ℝ)/4 * inputP T ht B := by
  have e := weighted_scale (cols T) (fun _ ↦ 1)
    (fun c ↦ if B (point ht c) then 1 else 0) a
  simp only [weighted, Nat.one_mul] at e
  unfold oneP inputP
  have g : (fun c ↦ sumFour (fun u ↦ if A (pairAt ht h c u) then 1 else 0)) =
      (fun c ↦ a * (if B (point ht c) then 1 else 0)) := funext fun c ↦ ha (point ht c)
  unfold total
  rw [g, e, Nat.cast_mul]
  rw [div_mul_div_comm, mul_comm (4:ℝ)]

theorem marginal (T : Nat) (ht : start ≤ T) (h : H) (B : X → Bool) :
    oneP T ht h (fun z ↦ B z.1) = inputP T ht B := by
  have e := scaled_event T ht h B (fun z ↦ B z.1) 4 (by
    intro y
    cases hy : B y <;> simp [sumFour, hy])
  norm_num at e
  exact e

theorem conditional (T : Nat) (ht : start ≤ T) (h : H) (x : X)
    (pos : 0 < inputP T ht (singleton x)) :
    oneP T ht h (fun z ↦ singleton x z.1 && z.2) / inputP T ht (singleton x) =
      1/4 + 3/4*(if predict h x then (1:ℝ) else 0) := by
  have e := scaled_event T ht h (singleton x) (fun z ↦ singleton x z.1 && z.2)
    (if predict h x then 4 else 1) (by
      intro y
      by_cases hy : y = x
      · subst y
        simp only [singleton, Bool.true_and, decide_true, ↓reduceIte]
        cases predict h x <;> decide
      · simp [singleton, hy, sumFour])
  rw [e, mul_div_cancel_right₀ _ pos.ne']
  cases predict h x <;> norm_num

private theorem normalized_prod (js : List Nat) (g : Nat → Nat) (d : ℝ) :
    ((js.map g).prod : ℝ) / d^js.length = (js.map (fun j ↦ (g j : ℝ) / d)).prod := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons, List.prod_cons, Nat.cast_mul, List.length_cons, pow_succ',
      List.map_cons, List.prod_cons, ← ih, div_mul_div_comm]

theorem iid_probability (T : Nat) (ht : start ≤ T) (h : H) (B : Nat → X × Bool → Bool) :
    jointP T ht h B = ((List.range T).map (fun j ↦ oneP T ht h (B j))).prod := by
  unfold jointP volume oneP
  rw [iid_total (cols T) T (fun j c u ↦ if B j (pairAt ht h c u) then 1 else 0),
    ← mul_pow]
  simpa only [List.length_range] using normalized_prod (List.range T)
    (fun j ↦ total (cols T) (fun c ↦ sumFour (fun u ↦ if B j (pairAt ht h c u) then 1 else 0)))
    ((T:ℝ)^3*4)

theorem oneP_univ (T : Nat) (ht : start ≤ T) (h : H) :
    oneP T ht h (fun _ ↦ true) = 1 := by
  have t : 0 < T := lt_of_lt_of_le (by decide : 0 < start) ht
  unfold oneP
  rw [total_const, show (cols T).length = T^3 from indices_length _]
  have d : (T:ℝ)^3*4 ≠ 0 := by positivity
  norm_num [sumFour, d]

theorem jointP_univ (T : Nat) (ht : start ≤ T) (h : H) :
    jointP T ht h (fun _ _ ↦ true) = 1 := by
  rw [iid_probability]
  simp [oneP_univ]

private theorem pair_total (xs : List (List Nat)) (es : List Env) (f : List Nat → Env → Nat) :
    total (paired xs es) (fun s ↦ f s.1 s.2) = total xs (fun l ↦ total es (f l)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [total, paired, List.map_map, Function.comp_def] at ih ⊢
    exact ih

def cylinder {T : Nat} (ht : start ≤ T) (h : H)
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

def initial {T : Nat} (ht : start ≤ T) (h : H) (s : Scenario) (j : Nat) : X × Bool :=
  pairAt ht h (atPos s.1 j) (s.2 j)

variable {Ω : Type} [MeasurableSpace Ω]
theorem joint_cylinder {T : Nat} (ht : start ≤ T) (h : H) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Nat → X × Bool → Bool) (E : Set Ω) (he : MeasurableSet E) :
    (mix (scenarios T) μ).real {z | (∀ j < T, B j (initial ht h z.sample j) = true) ∧ z.coin ∈ E}
    = ((List.range T).map (fun j ↦ oneP T ht h (B j))).prod * μ.real E := by
  have e := mix_rect (scenarios T) (valid_length T ht) μ (cylinder ht h B) E he
  rw [scen_event, iid_probability] at e
  simpa only [cylinder, List.all_eq_true,List.mem_range,initial] using e

theorem coord_prob {T : Nat} (ht : start ≤ T) (h : H) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (i : Nat) (hi : i < T) (B : X × Bool → Bool) :
    (mix (scenarios T) μ).real {z | B (initial ht h z.sample i) = true} = oneP T ht h B := by
  let b := fun j : Nat ↦ if j = i then B else (fun _ ↦ true)
  have e := joint_cylinder ht h μ b Set.univ MeasurableSet.univ
  have ev (s : Scenario) : (∀ j < T, b j (initial ht h s j) = true) ↔
      B (initial ht h s i) = true := by
    constructor
    · intro a; simpa [b] using a i hi
    · intro a j _
      by_cases hji : j = i
      · simpa [b,hji] using a
      simp [b,hji]
  have mul (js : List Nat) (nd : js.Nodup) :
      (js.map (fun j ↦ oneP T ht h (b j))).prod =
        if i ∈ js then oneP T ht h B else 1 := by
    induction js with
    | nil => simp
    | cons j js ih =>
      obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.prod_cons,ih nd']
      by_cases eq : j = i
      · subst j; simp [b,out]
      simp [b,eq,Ne.symm eq,oneP_univ]
  rw [mul _ List.nodup_range] at e
  simpa only [ev,Set.mem_univ,and_true,probReal_univ,mul_one,List.mem_range,hi,↓reduceIte] using e


theorem coord_input {T : Nat} (ht : start ≤ T) (h : H) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (i : Nat) (hi : i < T) (B : X → Bool) :
    (mix (scenarios T) μ).real {z | B (initial ht h z.sample i).1 = true} =
      (muT T ht).real {x | B x = true} := by
  rw [coord_prob ht h μ i hi (fun z ↦ B z.1), marginal,mu_apply]

theorem coord_label {T : Nat} (ht : start ≤ T) (h : H) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (i : Nat) (hi : i < T) (x : X)
    (pos : 0 < (muT T ht).real {x}) :
    (mix (scenarios T) μ).real {z | (initial ht h z.sample i).1 = x ∧
      (initial ht h z.sample i).2 = true} / (muT T ht).real {x} =
        1/4 + 3/4*(if predict h x then (1:ℝ) else 0) := by
  have inp : (muT T ht).real {x} = inputP T ht (singleton x) := by
    rw [← mu_apply]; simp [singleton]
  rw [inp] at pos ⊢
  have a := coord_prob ht h μ i hi (fun z ↦ singleton x z.1 && z.2)
  rw [← conditional T ht h x pos,← a]
  simp [singleton]
end C12.Matrix.Ber
