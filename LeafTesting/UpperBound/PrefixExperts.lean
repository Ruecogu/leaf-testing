import LeafTesting.UpperBound.OnlineRisk
import LeafTesting.UpperBound.BernoulliTips
import LeafTesting.Marginal.TunedPanel
import LeafTesting.UpperBound.PathBound

namespace C12.Shared
open Experts
variable {X W : Type} (a : Algorithm (List X) W)
noncomputable section

def withPast : Algorithm X (List X × W) where
  prob s x := a.prob s.2 (s.1 ++ [x])
  skip s x := (s.1 ++ [x],a.skip s.2 (s.1 ++ [x]))
  probe s x y := (s.1 ++ [x],a.probe s.2 (s.1 ++ [x]) y)
  legal _ _ := a.legal _ _

theorem feed (x : ℕ → X) (y : ℕ → Bool) (j n : ℕ) (w : W) :
    expected (withPast a) ((List.range' j n).map (fun k ↦ (x k,y k)))
      ((List.range j).map x,w) =
    expected a ((List.range' j n).map (fun k ↦ ((List.range (k+1)).map x,y k))) w := by
  induction n generalizing j w with
  | zero => rfl
  | succ n ih =>
    have e := congrArg (List.map x) (List.range_succ (n := j))
    simp only [List.map_append,List.map_cons,List.map_nil] at e
    simp only [List.range'_succ,List.map_cons,expected,withPast]
    rw [← e]
    simp only [withPast] at ih
    rw [ih,ih]
end
end C12.Shared

namespace C12.Matrix.Ber
open Experts Dim Upper Empirical Shared
theorem path_tuned {A : Type} (N T : ℕ) (b : Fin N → A → Bool) (ht : 0 < T)
    (hn : 2 ≤ N) (hu : N ≤ 2^T) :
    ∃ (a : Algorithm A (Weights (Fin N))) (w : Weights (Fin N)),
      ∀ (l : List (A × Bool)), l.length = T → ∀ i,
        expected a l w - (l.map (fun z => mistake (b i z.1) z.2)).sum ≤
          Real.sqrt (8*T*Real.log N) := by
  have : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  obtain ⟨gp,gu,_⟩ := exact_tune T N ht hn hu
  refine ⟨expertAlg b _ gp gu, ⟨_,(uniform_prior (Fin N)).1⟩,?_⟩
  intro l len i
  rw [Experts.simulation]
  have eq : (rounds b l).length = T := by simp [rounds,len]
  have h := recovered_finite (rounds b l) i (by rwa [eq]) (by simpa using hn)
    (by simpa [eq] using hu)
  have e := expect_total (Real.sqrt (Real.log N / (2*T))) (rounds b l)
    (fun _ => 1/(N:ℝ)) 0
  simp only [zero_add] at e
  simp only [eq,Fintype.card_fin,e] at h
  simpa only [Fintype.card_fin,Experts.errors,rounds,List.map_map,Function.comp_def] using h

theorem continuous_bound (T d : ℕ) (ht : 0 < T) (hd : 1 ≤ d)
    (dim : HasDim predict (fun _ ↦ True) d) :
    ∃ f ∈ risks .online T, ∀ g, f g ≤ Real.sqrt (8*T*Real.log (masks T d).length) := by
  let M := masks T d
  have hn : 2 ≤ M.length := by
    cases T with
    | zero => omega
    | succ t =>
      cases d with
      | zero => omega
      | succ k => exact masks_two t k
  let b := fun i : Fin M.length ↦ fun l : List X ↦ tips l (M.get i)
  obtain ⟨a,w,h⟩ := path_tuned M.length T b ht hn (length_masks_le T d)
  refine ⟨_,online_risk (withPast a) ([],w) T,?_⟩
  rintro ⟨x,y⟩
  obtain ⟨i,hi,e⟩ := tips_best T d dim x y
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp (show i ∈ M from hi)
  let l := (List.range T).map (fun j ↦ ((List.range (j+1)).map x,y j))
  have eq : expected (withPast a) ((List.range T).map (fun j ↦ (x j,y j))) ([],w) =
      expected a l w := by
    simpa only [List.range_eq_range',List.range'_zero,List.map_nil,l] using feed a x y 0 T w
  have best : (l.map (fun z ↦ mistake (b k z.1) z.2)).sum = (Q predict x (List.range T) y : ℝ) := by
    unfold l b
    rw [List.map_map,hk,← e]
    unfold rs
    congr 1
    apply List.map_congr_left
    intro j hj
    have le : j+1 ≤ T := List.mem_range.mp hj
    simp [List.take_range,min_eq_left le]
  have q := h l (by simp [l]) k
  rw [best,← eq] at q
  exact q
end C12.Matrix.Ber
