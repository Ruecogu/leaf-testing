import LeafTesting.Probability.Experiment
import LeafTesting.LowerBound.RealLoss
import LeafTesting.LowerBound.RealRate
open MeasureTheory
noncomputable section
namespace C12.Matrix
open Params Sampling Adaptive Protocol

def sampleSum (T : Nat) (f : List Nat → Env → Nat) :=
  total (draws (cols T) T) (fun l ↦ productSum (List.range T) (fun _ ↦ 0) (f l))

def gap (T : Nat) (ht : start ≤ T) (rule : List Nat → Policy) (i : Nat) : ℝ :=
  ((sampleSum T (cost T ht rule i) : ℝ) - sampleSum T (bench T ht i)) / volume T

theorem rs_diff {I : Type} (s : List I) (a b : I → Nat) (V : ℝ) :
    rs s (fun i ↦ ((a i : ℝ) - b i) / V) =
    ((total s a : ℝ) - total s b) / V := by
  induction s with
  | nil => simp [rs,total]
  | cons i s ih =>
    simp only [rs,total,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    rw [ih]; ring

theorem gap_average {T k n : Nat} (ht : start ≤ T) (p : Ready T k n)
    (big : Huge T) (q : Qualifies T k n (tables T)) (rule : List Nat → Policy) :
    ((rows T).length : ℝ)*(127*((n:ℝ)+1)/1024) ≤ rs (rows T) (gap T ht rule) := by
  unfold gap
  rw [rs_diff,rows,indices_length]
  have t : 0 < T := by have := p.large; omega
  have v : 0 < volume T := by unfold volume; positivity
  apply (le_div_iff₀ v).mpr
  change ((T^5 : Nat) : ℝ) * _ * volume T ≤
    (aggregate T (cost T ht rule) : ℝ) - aggregate T (bench T ht)
  have b : 1024 * (aggregate T (bench T ht) : ℝ) +
      127*((n:ℝ)+1)*((T:ℝ)^5*volume T) ≤ 1024*(aggregate T (cost T ht rule) : ℝ) := by
    unfold volume
    exact_mod_cast row_average ht p big q rule
  rw [Nat.cast_pow]
  linarith only [b]

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem gap_integrable (T : Nat) (ht : start ≤ T) (rule : Ω → List Nat → Policy)
    (hr : LegalRandom rule) (i : Nat) :
    Integrable (fun ω ↦ gap T ht (rule ω) i) μ := by
  have h : Integrable (fun ω ↦ (sampleSum T (cost T ht (rule ω) i) : ℝ)) μ := by
    apply total_int μ _ (fun l ω ↦ productSum (List.range T) (fun _ ↦ 0)
      (cost T ht (rule ω) i l))
    intro l
    simp only [← noise_total]
    exact total_int μ _ (fun e ω ↦ cost T ht (rule ω) i l e) (cost_integrable μ T ht rule hr i l)
  exact (h.sub (integrable_const _)).div_const _

def rate (T : Nat) : ℝ :=
  (127:ℝ)/16384 * Real.sqrt ((T:ℝ)*(⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ))

theorem coin_lower (T : Nat) (ht : start ≤ T) (rule : Ω → List Nat → Policy)
    (hr : LegalRandom rule) : ∃ i ∈ rows T, rate T ≤ ∫ ω, gap T ht (rule ω) i ∂μ := by
  obtain ⟨k,n,p,big,q⟩ := selected T ht
  have ne : rows T ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [rows,indices_length]
    have := p.large
    exact Nat.pow_pos (by omega)
  obtain ⟨i,hi,b⟩ := extract_mean μ (rows T) ne (fun i ω ↦ gap T ht (rule ω) i)
    (gap_integrable μ T ht rule hr) _ (fun ω ↦ gap_average ht p big q (rule ω))
  refine ⟨i,hi,?_⟩
  unfold rate
  rw [real_k p]
  exact (real_rate p).trans b

end C12.Matrix
