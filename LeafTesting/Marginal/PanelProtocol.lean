import LeafTesting.Marginal.PublicDraw
import LeafTesting.Marginal.PlanPolicy
namespace C12.Panels
open C12.Matrix Original Marginal MeasureTheory Empirical OrderPolicy
noncomputable section
variable {T d : ℕ} (P : Lottery T)
def decode (T : ℕ) (xs : List X) (j : Fin T) := xs.getD j.val (Classical.arbitrary X)
theorem decode_eq (x : ℕ → X) :
    decode T ((List.range T).map x) = fun i => x i.val := by
  funext i
  simp [decode,List.getD,i.isLt]

def rule : Learner P.A := fun z => toPool (policyOf (fun xs => P.tree z (decode T xs)))

theorem by_label (hp : Guarantee d P) (x : ℕ → X) (y : ℕ → Bool) (h : H) :
    P.law.avg (fun z => (fixedLoss (List.range T) (rule P z ((List.range T).map x)) y : ℝ)) ≤
      (errors (List.range T) (predict h ∘ x) y : ℝ) + paperEnvelope d T (fun j => x j) := by
  let s := fun j : Fin T => x j
  let v := fun j : Fin T => y j
  have e (z : P.A) : (fixedLoss (List.range T) (rule P z ((List.range T).map x)) y : ℝ) =
      cost (List.ofFn v) (play (P.tree z s) (List.ofFn v)) := by
    unfold rule
    rw [plan_score,decode_eq,range_map T y]
    · rw [List.length_range,decode_eq]
      exact P.valid _ _
  have g := hp s v h
  rw [game_cost T x y h] at g
  rw [show (fun z => (fixedLoss (List.range T) (rule P z ((List.range T).map x)) y : ℝ)) =
    (fun z => cost (List.ofFn v) (play (P.tree z s) (List.ofFn v))) from funext e]
  exact (sub_le_iff_le_add'.mp g)

theorem empirical_bound [MeasurableSpace P.A] [MeasurableSingletonClass P.A] (hp : Guarantee d P)
    (x : ℕ → X) (y : ℕ → Bool) :
    (∫ z, Regret.single T (rule P z) (x,y) ∂P.law.measure) ≤ paperEnvelope d T (fun j => x j) := by
  rw [P.law.mean_eq]
  let f := fun z => (fixedLoss (List.range T) (rule P z ((List.range T).map x)) y : ℝ)
  let c := (Q predict x (List.range T) y : ℝ)
  change P.law.avg (fun z => f z - c) ≤ _
  have b : P.law.avg f ≤ c + paperEnvelope d T (fun j => x j) :=
    by_label P hp x y (best predict x (List.range T) y)
  simp only [Original.Law.avg,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,P.law.norm,one_mul]
  exact sub_le_iff_le_add'.mpr b
end
end C12.Panels
