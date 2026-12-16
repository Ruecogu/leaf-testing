import LeafTesting.Marginal.BerPanels
import LeafTesting.Marginal.BerValue
import LeafTesting.Marginal.PanelTheorem
namespace C12.Matrix.Ber
open Panels Marginal Original Empirical
open scoped Classical
noncomputable section
variable {T : ℕ} (s : Fin T → X) (y : Fin T → Bool)
theorem labels_cost (h : H) :
    err h (Panels.labels s y) = ∑ j, Upper.mistake (predict h (s j)) (y j) := by
  rw [err,Panels.labels,List.map_ofFn,List.sum_ofFn]
  rfl

theorem game_cost (T : ℕ) (x : ℕ → X) (y : ℕ → Bool) (h : H) :
    err h (Panels.labels (fun j : Fin T => x j) (fun j => y j)) =
      (errors (List.range T) (predict h ∘ x) y : ℝ) := by
  rw [labels_cost,errors,range_map,List.sum_ofFn,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Upper.mistake]

def key {T : ℕ} (s : Fin T → X) : Key T :=
  (Finset.univ.filter (fun v ↦ ∃ h : H, ∀ j, predict h (s j) = v j),
   Finset.univ.filter (fun j ↦ s j ∉ exhaustion (cutoff T)))

theorem key_err {T : ℕ} (s t : Fin T → X) (e : key s = key t) (h : H) :
    ∃ g : H, ∀ j, predict g (t j) = predict h (s j) := by
  have mem : (fun j ↦ predict h (s j)) ∈ (key s).1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,fun _ ↦ rfl⟩
  rw [e] at mem
  exact (Finset.mem_filter.mp mem).2

theorem key_envelope {T : ℕ} (d : ℕ) (s t : Fin T → X) (e : key s = key t) :
    envelope d T s = envelope d T t := by
  have eq : outsideCount T (exhaustion (cutoff T)) s =
      outsideCount T (exhaustion (cutoff T)) t := by
    apply Finset.sum_congr rfl
    intro j _
    have hm : j ∈ (key s).2 ↔ j ∈ (key t).2 := by rw [e]
    simp [key] at hm
    by_cases a : s j ∈ exhaustion (cutoff T) <;> by_cases b : t j ∈ exhaustion (cutoff T) <;>
      simp_all only [not_true_eq_false,not_false_eq_true,iff_false,iff_true,↓reduceIte]
  unfold envelope
  rw [eq]


theorem key_paper {T : ℕ} (d : ℕ) (s t : Fin T → X) (e : key s = key t) :
    paperEnvelope d T s = paperEnvelope d T t := by
  exact congrArg (fun a => Real.sqrt (8*T*((exhaustion (cutoff T)).card:ℝ)*Real.log 2) + a)
    (add_left_cancel (key_envelope d s t e))

def Fits {T : ℕ} (d : ℕ) (s : Fin T → X) (D : Draw) :=
  Full T D ∧ ∀ (y : Fin T → Bool) (h : H),
    eval D (List.ofFn y) (Panels.cost (List.ofFn y)) - err h (Panels.labels s y) ≤ paperEnvelope d T s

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
    simpa [Panels.labels] using e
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

def Guarantee {T : ℕ} (d : ℕ) (P : Lottery T) :=
  ∀ (s : Fin T → X) (y : Fin T → Bool) (h : H),
    P.law.avg (fun z => Panels.cost (List.ofFn y) (play (P.tree z s) (List.ofFn y))) -
      err h (Panels.labels s y) ≤ paperEnvelope d T s

set_option maxHeartbeats 600000 in
theorem public_draw (T d : ℕ) (hd : Dim.HasDim predict (fun _ => True) d) (dp : 1 ≤ d) :
    ∃ P : Lottery T, Guarantee d P := by
  obtain ⟨G,hg⟩ := key_draws T d hd dp
  let B := fun i => (G i).law
  refine ⟨⟨(∀ i, (G i).A),_,bundle B,
    fun z s => (G (key s)).tree (z (key s)),fun z s => (hg s).1 _⟩,?_⟩
  intro s y h
  have e := bundle_avg B (key s) (fun z =>
    Panels.cost (List.ofFn y) (play ((G (key s)).tree z) (List.ofFn y)))
  exact (congrArg (fun v => v - err h (Panels.labels s y)) e).trans_le ((hg s).2 y h)

end
end C12.Matrix.Ber
