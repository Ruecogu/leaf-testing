import LeafTesting.UpperBound.IndividualSeed
import Mathlib.MeasureTheory.Measure.Stieltjes

namespace C12.Shared
open MeasureTheory Experts Panels Set
noncomputable section
def segment (u v : ℝ) := StieltjesFunction.id.measure.restrict (Ioc u v)
def coin := segment 0 1

theorem mass {u v : ℝ} (h : u ≤ v) : (segment u v).real univ = v-u := by
  rw [Measure.real, segment, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr h)

instance finite (u v : ℝ) : IsFiniteMeasure (segment u v) := by
  constructor
  rw [segment, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
  exact ENNReal.ofReal_lt_top

instance prob : IsProbabilityMeasure coin := by
  constructor
  rw [coin, segment, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
  change ENNReal.ofReal (1-0) = 1
  simp

theorem split {u c v : ℝ} (h : u ≤ c) (k : c ≤ v) :
    segment u v = segment u c + segment c v := by
  unfold segment
  have hd : Disjoint (Ioc u c) (Ioc c v) :=
    Set.disjoint_left.mpr (fun _ a b ↦ (not_lt.mpr a.2) b.1)
  rw [← Measure.restrict_union hd
    measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc h k]

variable {X W : Type} (a : Algorithm X W)

/-- The probe decision uses the current input and the old state. -/
def run (z : ℝ) : List (X × Bool) → W → ℝ → ℝ → List Bool
  | [], _, _, _ => []
  | (x,y)::l, w, u, v =>
    let c := u + (v-u)*a.prob w x
    if z ≤ c then true :: run z l (a.probe w x y) u c
    else false :: run z l (a.skip w x) c v

theorem causal (z : ℝ) (l r : List (X × Bool)) (w : W) (u v : ℝ) :
    (run a z (l ++ r) w u v).take l.length = run a z l w u v := by
  induction l generalizing w u v with
  | nil => simp [run]
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    simp only [List.cons_append,List.length_cons,run]
    split <;> simp only [List.take_succ_cons,ih]

theorem integrate (l : List (X × Bool)) (w : W) (u v : ℝ) (h : u ≤ v)
    (f : List Bool → ℝ) :
    Integrable (fun z ↦ f (run a z l w u v)) (segment u v) ∧
    (∫ z, f (run a z l w u v) ∂segment u v) = (v-u)*kernel a l w f := by
  induction l generalizing w u v f with
  | nil =>
    simp only [run, kernel,integrable_const,integral_const,mass h,smul_eq_mul,and_self,eq_self]
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    let c := u + (v-u)*a.prob w x
    have lo : u ≤ c := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (a.legal w x).1)
    have hi : c ≤ v := by unfold c; nlinarith [(a.legal w x).2]
    let g := fun z ↦ f (run a z ((x,y)::l) w u v)
    have L : g =ᵐ[segment u c] fun z ↦ f (true :: run a z l (a.probe w x y) u c) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      simp only [g,run,ite_eq_left (show z ≤ u + (v-u)*a.prob w x from hz.2),c]
    have R : g =ᵐ[segment c v] fun z ↦ f (false :: run a z l (a.skip w x) c v) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      simp only [g,run,ite_eq_right (not_le.mpr (show u + (v-u)*a.prob w x < z from hz.1)),c]
    obtain ⟨il,el⟩ := ih (a.probe w x y) u c lo (fun t ↦ f (true::t))
    obtain ⟨ir,er⟩ := ih (a.skip w x) c v hi (fun t ↦ f (false::t))
    have gl := il.congr L.symm
    have gr := ir.congr R.symm
    rw [split lo hi]
    refine ⟨gl.add_measure gr,?_⟩
    rw [integral_add_measure gl gr,integral_congr_ae L,integral_congr_ae R,el,er,kernel]
    unfold c
    ring

theorem shared (l : List (X × Bool)) (w : W) (f : List Bool → ℝ) :
    Integrable (fun z ↦ f (run a z l w 0 1)) coin ∧
    (∫ z, f (run a z l w 0 1) ∂coin) = kernel a l w f := by
  simpa only [sub_zero,one_mul,coin] using integrate a l w 0 1 zero_le_one f

end
end C12.Shared
