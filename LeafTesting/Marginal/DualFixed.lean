import LeafTesting.Marginal.DualCover
import LeafTesting.Marginal.DualReplay
import LeafTesting.Marginal.DualPath
import LeafTesting.UpperBound.GridNoise
namespace C12.Dual
open Upper C12.Matrix Protocol Empirical
noncomputable section
open scoped Classical

def overhead (T d : Nat) (F : Finset X) (g : Bool → ℝ) :=
  Real.log ((headMasks F).length:ℝ)/g false + Real.log ((Dim.masks T d).length:ℝ)/g true

def fee (T : Nat) (F : Finset X) (g : Bool → ℝ) (x : Nat → X) :=
  rs (List.range T) (fun j => 2*g (decide (x j ∉ F)) + 1/(T:ℝ))

theorem fixed (T d : Nat) (ht : 0 < T) (hd : Dim.HasDim predict (fun _ => True) d)
    (F : Finset X) (g : Bool → ℝ) (hg : ∀ u, 0 < g u) (gu : ∀ u, g u < 1)
    (x : Nat → X) (h : H) :
    let a := advice T d F g ((List.range T).map x)
    gridAvg T T (fun l => Elim.excess (List.range T) (policy T a l) (predict h ∘ x)) ≤
      overhead T d F g + fee T F g x := by
  intro a
  obtain ⟨i,hi,rep⟩ := cover T d hd F g x h
  apply grid_noise T ht
  intro y
  simp only [replay_loss]
  have ub := run_bound T ht a i hi hg gu y (List.range T) (fun _ _ => 1) (fun _ _ => by norm_num)
  have c : rs (List.range T) (fun j => mistake (a.b j (i (a.side j))) (y j)) =
      (errors (List.range T) (predict h ∘ x) y:ℝ) := by
    refine Eq.trans ?_ (rs_cast (List.range T)
      (fun j => if (predict h ∘ x) j == y j then 0 else 1))
    unfold rs
    congr 1
    apply List.map_congr_left
    intro j hj
    simp only [show a.b j (i (a.side j)) = predict h (x j) from rep j hj]
    simp [mistake]
  have f : rs (List.range T) (fun j => 2*a.g (a.side j)+1/(T:ℝ)) = fee T F g x := by
    unfold fee rs
    congr 1
    apply List.map_congr_left
    intro j hj
    simp [a,advice,pointAt_map T x j hj]
  have p : valPot a i (fun _ _ => 1) = overhead T d F g := by
    simp [valPot,overhead,pot_init,a,advice]
  rw [List.length_range,c,f,p,add_assoc] at ub
  exact ub
end
end C12.Dual
