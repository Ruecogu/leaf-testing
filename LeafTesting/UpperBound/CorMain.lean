import LeafTesting.UpperBound.HorizonBound
import LeafTesting.LowerBound.RegretLower
import LeafTesting.UpperBound.GridRisk
import LeafTesting.UpperBound.UpperRate
import LeafTesting.UpperBound.PrefixTips

noncomputable section
namespace C12.Upper
open C12.Matrix Regret Dim OrderPolicy Empirical

theorem online_bound (T d : Nat) (ht : start ≤ T) (hd : 1 ≤ d) (hu : d ≤ 20)
    (dim : HasDim predict (fun _ ↦ True) d) :
    ∃ f ∈ risks .online T, ∀ g, f g ≤ 3*Real.sqrt ((d:ℝ)*T*Real.log T) := by
  obtain ⟨γ,hg,gu,tune⟩ := tuning T d ht hd hu
  have tp : 0 < T := lt_of_lt_of_le (by decide : 0 < start) ht
  let M := masks T d
  let a := online T M γ
  refine ⟨_, grid_risk T tp a, ?_⟩
  rintro ⟨x,y⟩
  obtain ⟨i,hi,best⟩ := tips_best T d dim x y
  let b := forecast ((List.range T).map x)
  have follow : rs (List.range T) (fun j ↦ mistake (b j i) (y j)) =
      (Q predict x (List.range T) y : ℝ) := by
    simpa only [b,forecast,List.map_take] using best
  have h := path_bound T tp M i hi γ hg gu b y (List.range T) (fun _ ↦ 1) (fun _ ↦ by norm_num)
  rw [List.length_range,follow,pot_init] at h
  let q := (Q predict x (List.range T) y : ℝ)
  have rep (l : List Nat) : single T (toPool (toList (a l))) (x,y) =
      -q + path T M γ b y (List.range T) (fun _ ↦ 1) l := by
    unfold a
    rw [play_path,sub_eq_add_neg,add_comm]
  simp only [rep]
  rw [grid_add T T tp]
  apply le_trans _ tune
  have cancel : (T:ℝ)*(1/(T:ℝ)) = 1 := by
    have t : 0 < (T:ℝ) := by exact_mod_cast tp
    field_simp
  unfold q M at *
  linarith only [h,cancel]

end C12.Upper

namespace C12.Matrix
open Regret Dim

/-- Corollary for the single class of thm_pool. Only private coins are integrated
    for each fixed labeled sequence. -/
theorem cor_main :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ 20 ∧ HasDim predict (fun _ ↦ True) d ∧
      ∀ T ≥ start,
      (127:ℝ)/8192 * Real.sqrt ((T:ℝ)*(⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ)) ≤ value .pool T ∧
      value .pool T ≤ value .list T ∧
      value .list T ≤ value .online T ∧
      value .online T ≤ 3 * Real.sqrt ((d:ℝ)*T*Real.log T) := by
  obtain ⟨d,hd,hu,dim⟩ := dimension
  exact ⟨d,hd,hu,dim,fun T ht ↦ lower_chain T ht _ (Upper.online_bound T d ht hd hu dim)⟩

end C12.Matrix
