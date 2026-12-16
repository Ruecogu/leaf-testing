import LeafTesting.LowerBound.BernoulliStatement
import LeafTesting.Bandit.Arrival

namespace C12.Matrix.Ber
open Protocol Adaptive Empirical MeasureTheory
noncomputable section

structure Paid where
  pos : ℕ
  act : Bool
  cost : ℝ

abbrev Ledger := List Paid
abbrev CostPolicy := Ledger → (xs : List ℕ) → xs ≠ [] → {j : ℕ // j ∈ xs} × Bool
abbrev CostLearner (Ω : Type) := Ω → List X → CostPolicy

def bill : Observation → Paid
  | .skip j => ⟨j,false,1/2⟩
  | .probe j y => ⟨j,true,chosenCost true y⟩

def observe (p : Paid) : Observation :=
  if p.act then .probe p.pos (decide (p.cost = 0)) else .skip p.pos

theorem read_bill (o : Observation) : observe (bill o) = o := by
  cases o with
  | skip => rfl
  | probe j y => cases y <;> norm_num [observe,bill,chosenCost,Bandit.twiceCost]

def translate (π : CostPolicy) : Policy := fun h ↦ π (h.map bill)
def asCost (π : Policy) : CostPolicy := fun h ↦ π (h.map observe)

theorem translate_asCost (π : Policy) : translate (asCost π) = π := by
  funext h
  simp [translate,asCost,List.map_map,Function.comp_def,read_bill]

def paidRun (π : CostPolicy) (y : ℕ → Bool) : ℕ → Ledger → List ℕ → Ledger
  | 0,_,_ => []
  | t+1,h,xs =>
    if ne : xs = [] then [] else
      let d := π h xs ne
      let j := d.1.val
      let u : Paid := ⟨j,d.2,chosenCost d.2 (y j)⟩
      u :: paidRun π y t (u::h) (xs.erase j)

/-- The amount actually recorded is used in the regret sum. -/
def paidGap (p y : ℕ → Bool) : Ledger → ℝ
  | [] => 0
  | u::l => u.cost - chosenCost (p u.pos) (y u.pos) + paidGap p y l

theorem paid_sim (π : CostPolicy) (p y : ℕ → Bool) (t : ℕ) (h : History) (xs : List ℕ) :
    let obs := execute (translate π) y (fun _ ↦ 0) t h xs
    let l := paidRun π y t (h.map bill) xs
    l = obs.map bill ∧ paidGap p y l = trajectoryDiff p y obs := by
  induction t generalizing h xs with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    by_cases ne : xs = []
    · simp [ne,paidRun,execute,paidGap,trajectoryDiff]
    let j := (π (h.map bill) xs ne).1.val
    have z (v : Bool) : chosenCost false v = 1/2 := by norm_num [chosenCost,Bandit.twiceCost]
    cases a : (π (h.map bill) xs ne).2 with
    | false =>
      obtain ⟨u,v⟩ := ih (.skip j::h) (xs.erase j)
      simp only [List.map_cons,bill,one_div] at u v
      simp [paidRun,execute,ne,translate,a,paidGap,trajectoryDiff,bill,z]
      exact ⟨u,v⟩
    | true =>
      obtain ⟨u,v⟩ := ih (.probe j (y j)::h) (xs.erase j)
      simp only [List.map_cons,bill] at u v
      simp [paidRun,execute,ne,translate,a,paidGap,trajectoryDiff,bill]
      exact ⟨u,v⟩

variable {Ω : Type} [MeasurableSpace Ω]
def CostMeas (A : CostLearner Ω) : Prop :=
  ∀ l h xs ne c, MeasurableSet {ω | A ω l h xs ne = c}

def decodeRule (A : CostLearner Ω) : Learner Ω := fun ω l ↦ translate (A ω l)
def encodeRule (A : Learner Ω) : CostLearner Ω := fun ω l ↦ asCost (A ω l)

theorem decode_meas {A : CostLearner Ω} (ha : CostMeas A) : Admissible (decodeRule A) :=
  fun l h ↦ ha l (h.map bill)
theorem encode_meas {A : Learner Ω} (ha : Admissible A) : CostMeas (encodeRule A) :=
  fun l h ↦ ha l (h.map observe)

def paidDiff (T : ℕ) (A : CostLearner Ω) (h : H) (ω : Ω) (xy : ℕ → X × Bool) : ℝ :=
  let xs := List.range T
  let x := fun j ↦ (xy j).1
  let y := fun j ↦ (xy j).2
  paidGap (predict h ∘ x) y (paidRun (A ω (xs.map x)) y xs.length [] xs)

omit [MeasurableSpace Ω] in
theorem paid_half (T : ℕ) (A : CostLearner Ω) (h : H) (ω : Ω) (xy : ℕ → X × Bool) :
    paidDiff T A h ω xy = lossDiff T (decodeRule A) h ω xy / 2 := by
  let xs := List.range T
  let x := fun j ↦ (xy j).1
  let y := fun j ↦ (xy j).2
  let π := A ω (xs.map x)
  let obs := play xs (translate π) y (fun _ ↦ 0)
  have perm : (processed obs).Perm xs :=
    execute_processes_all (translate π) y (fun _ ↦ 0) xs.length [] xs (Nat.le_refl _)
  have eq : errors (processed obs) (predict h ∘ x) y = errors xs (predict h ∘ x) y :=
    (perm.map (fun j ↦ if (predict h ∘ x) j == y j then 0 else 1)).sum_eq
  refine (paid_sim π (predict h ∘ x) y xs.length [] xs).2.trans ?_
  change trajectoryDiff (predict h ∘ x) y obs =
    ((score y obs : ℝ) - errors xs (predict h ∘ x) y) / 2
  rw [trajectory_eq, eq]

end
end C12.Matrix.Ber
