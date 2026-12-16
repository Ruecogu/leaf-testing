import LeafTesting.Marginal.PanelMerge
import LeafTesting.Marginal.PanelRate
import LeafTesting.Marginal.PublicKey
import LeafTesting.UpperBound.SeedFamily
import LeafTesting.UpperBound.SeedIntegral
namespace C12.Panels
open C12.Matrix Original Marginal
noncomputable section
open scoped Classical
def Fits {T : ℕ} (d : ℕ) (s : Fin T → X) (D : Draw) :=
  Full T D ∧ ∀ (y : Fin T → Bool) (h : H),
    eval D (List.ofFn y) (cost (List.ofFn y)) - err h (labels s y) ≤ paperEnvelope d T s

theorem fit_exists {T : ℕ} (d : ℕ) (hd : Dim.HasDim predict (fun _ => True) d)
    (dp : 1 ≤ d) (s : Fin T → X) : ∃ D : Draw, Fits d s D := by
  obtain ⟨D,q⟩ := grouped (List.ofFn s) (exhaustion (cutoff T)) d hd dp
  refine ⟨D,?_,?_⟩
  · intro z ys hy
    let y := fun i : Fin T => ys[i.val]'(by omega)
    have eq : List.ofFn y = ys := by
      apply List.ext_getElem
      · simp [hy]
      intro i hi hj
      simp [y]
    have e := (q _ (labels_x s y)).1 z
    rw [labels_y,eq] at e
    simpa [labels] using e
  · intro y h
    have e := ((q _ (labels_x s y)).2 h).trans (panel_rate d s _ (labels_x s y))
    rwa [riskCost,labels_y] at e

theorem fit_transfer {T d : ℕ} {D : Draw} (s t : Fin T → X) (e : key s = key t)
    (q : Fits d t D) : Fits d s D := by
  refine ⟨q.1,fun y h => ?_⟩
  obtain ⟨g,hg⟩ := key_err s t e h
  have w := q.2 y g
  rw [labels_cost,key_paper d s t e]
  simpa only [labels_cost,hg] using w

theorem key_draws (T d : ℕ) (hd : Dim.HasDim predict (fun _ => True) d) (dp : 1 ≤ d) :
    ∃ G : Key T → Draw, ∀ s : Fin T → X, Fits d s (G (key s)) := by
  have each (k : Key T) : ∃ D : Draw, ∀ s : Fin T → X, key s = k → Fits d s D := by
    by_cases h : ∃ s : Fin T → X, key s = k
    · obtain ⟨t,ht⟩ := h
      obtain ⟨D,q⟩ := fit_exists d hd dp t
      exact ⟨D,fun s e => fit_transfer s t (e.trans ht.symm) q⟩
    exact ⟨emptyDraw,fun s e => False.elim (h ⟨s,e⟩)⟩
  exact ⟨fun k => Classical.choose (each k),fun s => Classical.choose_spec (each (key s)) s rfl⟩

structure Lottery (T : ℕ) where
  A : Type
  fin : Fintype A
  law : @Law A fin
  tree : A → (Fin T → X) → Plan
  valid : ∀ z s, Valid T (tree z s)
attribute [instance] Lottery.fin

def Guarantee {T : ℕ} (d : ℕ) (P : Lottery T) :=
  ∀ (s : Fin T → X) (y : Fin T → Bool) (h : H),
    P.law.avg (fun z => cost (List.ofFn y) (play (P.tree z s) (List.ofFn y))) -
      err h (labels s y) ≤ paperEnvelope d T s

set_option maxHeartbeats 600000 in
theorem public_draw (T d : ℕ) (hd : Dim.HasDim predict (fun _ => True) d) (dp : 1 ≤ d) :
    ∃ P : Lottery T, Guarantee d P := by
  obtain ⟨G,hg⟩ := key_draws T d hd dp
  let B := fun i => (G i).law
  refine ⟨⟨(∀ i, (G i).A),_,bundle B,
    fun z s => (G (key s)).tree (z (key s)),fun z s => (hg s).1 _⟩,?_⟩
  intro s y h
  have e := bundle_avg B (key s) (fun z =>
    cost (List.ofFn y) (play ((G (key s)).tree z) (List.ofFn y)))
  exact (congrArg (fun v => v - err h (labels s y)) e).trans_le ((hg s).2 y h)
end
end C12.Panels
