import LeafTesting.Pointwise.StarCharge
import LeafTesting.Construction.BinaryMoment
import LeafTesting.Pointwise.StarLimit
namespace C12.Star
open Protocol Adaptive Elim MeasureTheory Filter
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω]

structure Run (Ω : Type) where
  input : Ω → Nat → Nat
  rule : Ω → Policy
  noise : Ω → Env

def mark (a : Run Ω) (i : Nat) (w : Ω) : Rule := fun p => decide (i = a.input w p)
def probe (T : Nat) (a : Run Ω) (i : Nat) (w : Ω) :=
  paid T (a.rule w) (mark a i w) (a.noise w)
def charge (T : Nat) (a : Run Ω) (r : Ω → Rule) (w : Ω) :=
  (Adaptive.cost (r w) (play (List.range T) (a.rule w) (r w) (a.noise w)):ℝ)/2
def count (T : Nat) (a : Run Ω) (i : Nat) (w : Ω) :=
  (hits (mark a i w) (List.range T):ℝ)
def zero : Ω → Rule := fun _ _ => false

structure Regular (T : Nat) (μ : Measure Ω) (a : Run Ω) (u : Nat → ℝ) : Prop where
  ip : ∀ i, Integrable (probe T a i) μ
  ic : ∀ i, Integrable (charge T a (mark a i)) μ
  iz : Integrable (charge T a zero) μ
  moments : ∀ i, Integrable (count T a i) μ ∧ (∫ w, count T a i w ∂μ) = T*u i ∧
    Integrable (fun w => count T a i w ^ 2) μ ∧
    (∫ w, count T a i w ^ 2 ∂μ) ≤ T*u i+(T*u i)^2

theorem divergence {W : Nat → Type} [∀ T, MeasurableSpace (W T)]
    (μ : ∀ T, Measure (W T)) (a : ∀ T, Run (W T)) (u : Nat → ℝ)
    (up : ∀ i, 0 < u i) (reg : ∀ T, Regular T (μ T) (a T) u)
    (sub : ∀ i, Tendsto (fun T =>
      (∫ w, charge T (a T) (mark (a T) i) w ∂μ T) / T) atTop (nhds 0)) :
    Tendsto (fun T => ∫ w, charge T (a T) zero w ∂μ T) atTop atTop := by
  refine star_limit _ _ u (fun i T => ∫ w, probe T (a T) i w ∂μ T) up sub ?_ ?_
  · intro i T ht
    obtain ⟨hn,eq,hs,bs⟩ := (reg T).moments i
    let c := 4*(T:ℝ)*u i
    have hc : 0 < c := by unfold c; linarith
    have hi := (reg T).ic i
    have hp := ((reg T).ip i).const_mul c
    have h := integral_mono hn ((hi.add hp).add (hs.div_const c))
      (fun w => paid_bound T ((a T).rule w) (mark (a T) i w) ((a T).noise w) c hc)
    rw [eq,integral_add' (hi.add hp) (hs.div_const c),integral_add' hi hp,integral_const_mul,integral_div] at h
    exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right bs hc.le))
  · intro J T
    have hp (i : Nat) (_ : i ∈ Finset.range J) := (reg T).ip i
    rw [← integral_finsetSum _ hp, ← integral_const_mul]
    apply integral_mono (integrable_finsetSum _ hp) ((reg T).iz.const_mul 2)
    intro w
    have d : ∀ p i j, mark (a T) i w p = true → mark (a T) j w p = true → i=j := by
      simp [mark]
    have k := paid_sum T J ((a T).rule w) (fun i => mark (a T) i w)
      ((a T).noise w) d
    refine k.trans_eq ?_
    unfold charge zero
    ring
end
end C12.Star
