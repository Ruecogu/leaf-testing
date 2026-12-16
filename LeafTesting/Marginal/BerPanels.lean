import LeafTesting.LowerBound.BernoulliStatement
import LeafTesting.Marginal.PanelTheorem

/- Specialize the panel covers and comparisons to the Bernoulli witness.
   Position indexing, splitting the sample, sampling the plans and merging
   them are the same class-independent operations as in C12.Panels. -/
namespace C12.Matrix.Ber
open C12.Panels (inPart outPart indexed index_map index_labels Draw Full emptyDraw
  full_empty full_sample sample sample_cost eval tuned_panel joined play riskCost part_maps join_eval)
open Dim Upper
noncomputable section

def err (h : H) (l : List (X × Bool)) :=
  (l.map (fun z ↦ mistake (predict h z.1) z.2)).sum

theorem split_err (F : Finset X) (l : List (X × Bool)) (h : H) :
    err h (inPart F l) + err h (outPart F l) = err h l := by
  induction l with
  | nil => simp [err,inPart,outPart]
  | cons z l ih =>
    by_cases hz : z.1 ∈ F <;> simp [err,inPart,outPart,hz] at ih ⊢ <;> rw [← ih] <;> ring

theorem index_error (l : List (X × Bool)) (b : ℕ → Bool) (h : H)
    (hb : ∀ j : ℕ, (hj : j < l.length) → b j = predict h l[j].1) :
    ((indexed l).map (fun z => mistake (b z.1) z.2)).sum =
      (l.map (fun z => mistake (predict h z.1) z.2)).sum := by
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [indexed]
  intro j hj hk
  have hj' : j < l.length := by simpa using hk
  simp [indexed,hb j hj']

theorem head_panel (xs : List X) (F : Finset X) (hF : ∀ x ∈ xs, x ∈ F) (ht : 0 < xs.length) :
    ∃ (N : ℕ) (b : Fin N → X → Bool), 2 ≤ N ∧ N ≤ 2^xs.length ∧
      Real.log N ≤ F.card * Real.log 2 ∧ ∀ h : H, ∃ i, ∀ x ∈ xs, b i x = predict h x := by
  classical
  let S := xs.toFinset
  have sub : S ⊆ F := fun x hx ↦ hF x (List.mem_toFinset.mp hx)
  have pos : 1 ≤ S.card := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs (List.ne_nil_of_length_pos ht)
    exact Finset.card_pos.mpr ⟨x,List.mem_toFinset.mpr hx⟩
  have card : Fintype.card (↥S → Bool) = 2^S.card := by simp
  let e := Fintype.equivFinOfCardEq card
  let b := fun (i : Fin (2^S.card)) (x : X) ↦ if hx : x ∈ S then e.symm i ⟨x,hx⟩ else false
  refine ⟨2^S.card,b,?_,?_,?_,?_⟩
  · simpa using Nat.pow_le_pow_right (by decide : 0 < 2) pos
  · exact Nat.pow_le_pow_right (by decide) (List.toFinset_card_le xs)
  · rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card sub))
      (Real.log_nonneg (by norm_num))
  · intro h
    refine ⟨e (fun y ↦ predict h y.val),?_⟩
    intro x hx
    have hs : x ∈ S := List.mem_toFinset.mpr hx
    simp [b,hs]

private theorem mask_limits (t d : ℕ) (ht : 0 < t) (dp : 1 ≤ d) :
    let N := (masks t (min d t)).length
    2 ≤ N ∧ N ≤ 2^t ∧ Real.log N ≤ d * Real.log (Real.exp 1*t) := by
  let k := min d t
  have hk : 1 ≤ k := le_min dp ht
  have two : 2 ≤ (masks t k).length := by
    have aux (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ (masks a b).length := by
      cases a with
      | zero => omega
      | succ a =>
        cases b with
        | zero => omega
        | succ b => exact masks_two a b
    exact aux t k ht hk
  refine ⟨two, count_binary t k, ?_⟩
  have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have kd : (k:ℝ) ≤ d := by exact_mod_cast min_le_left d t
  have mp : (0:ℝ) < (masks t k).length := by exact_mod_cast masks_pos t k
  have e : 1 ≤ Real.exp 1*t :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by norm_num)) tp
  have q := Real.log_le_log mp (sharp_count t k hk (min_le_right d t))
  rw [Real.log_pow] at q
  have u : Real.log (Real.exp 1*t/k) ≤ Real.log (Real.exp 1*t) :=
    Real.log_le_log (by positivity) (div_le_self (by positivity) kp)
  exact q.trans ((mul_le_mul_of_nonneg_left u (Nat.cast_nonneg k)).trans
    (mul_le_mul_of_nonneg_right kd (Real.log_nonneg e)))

theorem tail_panel (xs : List X) (d : ℕ) (hd : Dim.HasDim predict (fun _ => True) d)
    (dp : 1 ≤ d) (ht : 0 < xs.length) :
    ∃ (N : ℕ) (b : Fin N → ℕ → Bool), 2 ≤ N ∧ N ≤ 2^xs.length ∧
      Real.log N ≤ d * Real.log (Real.exp 1*xs.length) ∧
      ∀ h : H, ∃ i, ∀ j : ℕ, (hj : j < xs.length) → b i j = predict h xs[j] := by
  by_cases short : xs.length < d
  · let m := xs.length
    have mp : 1 ≤ m := ht
    have c : Fintype.card (Fin m → Bool) = 2^m := by simp
    let e := Fintype.equivFinOfCardEq c
    let b := fun (i : Fin (2^m)) (j : ℕ) => if hj : j < m then e.symm i ⟨j,hj⟩ else false
    refine ⟨2^m,b,?_,le_rfl,?_,?_⟩
    · simpa using Nat.pow_le_pow_right (by decide : 0 < 2) mp
    · have one : (1:ℝ) ≤ m := by exact_mod_cast mp
      have md : (m:ℝ) ≤ d := by exact_mod_cast short.le
      have logtwo : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,
        Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp]
      exact mul_le_mul md (by linarith [Real.log_nonneg one] : Real.log 2 ≤ 1 + Real.log m)
        (Real.log_nonneg (by norm_num)) (by positivity)
    · intro h
      refine ⟨e (fun j => predict h xs[j.val]),?_⟩
      intro j hj
      simp [b,show j < m from hj]
  let M := masks xs.length (min d xs.length)
  let b := fun (i : Fin M.length) (j : ℕ) ↦
    (expert predict (fun _ ↦ True) (M.get i) xs)[j]?.getD false
  obtain ⟨two,binary,logs⟩ := mask_limits xs.length d ht dp
  refine ⟨M.length,b,two,binary,logs,?_⟩
  intro h
  have bound : ¬ Shat predict (d+1) (fun _ ↦ True) := fun e ↦
    Nat.not_succ_le_self _ (hd.2 _ e)
  obtain ⟨m,l,c,e⟩ := expert_cover predict h xs bound True.intro
  have mem : m ∈ M := (mem_masks m _ _).mpr
    ⟨l, le_min c (List.count_le_length.trans l.le)⟩
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp mem
  refine ⟨i,?_⟩
  intro j hj
  unfold b
  rw [eq,e]
  simp [hj]

theorem head_draw (xs : List X) (F : Finset X) (hF : ∀ x ∈ xs, x ∈ F) :
    ∃ D : Draw, Full xs.length D ∧ ∀ l : List (X × Bool), l.map Prod.fst = xs → ∀ h : H,
      eval D (l.map Prod.snd) (C12.Panels.cost (l.map Prod.snd)) - err h l ≤
        Real.sqrt (8*xs.length*(F.card:ℝ)*Real.log 2) := by
  by_cases ht : xs = []
  · subst xs
    refine ⟨emptyDraw,full_empty,?_⟩
    intro l hl h
    have : l = [] := by simpa using hl
    subst l
    simp [eval,Original.Law.avg,C12.Panels.cost,err]
  obtain ⟨N,b,hn,hu,lg,cover⟩ := head_panel xs F hF (List.length_pos_of_ne_nil ht)
  obtain ⟨a,w,bound⟩ := tuned_panel N xs.length b (List.length_pos_of_ne_nil ht) hn hu
  refine ⟨sample a xs w,full_sample a xs w,?_⟩
  intro l hl h
  obtain ⟨i,eq⟩ := cover h
  have len : l.length = xs.length := by rw [← hl,List.length_map]
  have cost_eq : err h l = (l.map (fun z ↦ Upper.mistake (b i z.1) z.2)).sum := by
    unfold err
    congr 1
    apply List.map_congr_left
    intro z hz
    have mem : z.1 ∈ xs := hl ▸ List.mem_map_of_mem (f := Prod.fst) hz
    rw [eq z.1 mem]
  have e := sample_cost a l w
  rw [hl] at e
  rw [e,cost_eq]
  apply (bound l len i).trans
  apply Real.sqrt_le_sqrt
  rw [mul_assoc (8*(xs.length:ℝ))]
  exact mul_le_mul_of_nonneg_left lg (by positivity)

theorem tail_draw (xs : List X) (d : ℕ) (hd : Dim.HasDim predict (fun _ => True) d)
    (dp : 1 ≤ d) :
    ∃ D : Draw, Full xs.length D ∧ ∀ l : List (X × Bool), l.map Prod.fst = xs →
      ∀ h : H, eval D (l.map Prod.snd) (C12.Panels.cost (l.map Prod.snd)) - err h l ≤
        Real.sqrt (8*xs.length*(d:ℝ)*Real.log (Real.exp 1*xs.length)) := by
  by_cases ht : xs.length = 0
  · refine ⟨emptyDraw,ht.symm ▸ full_empty,?_⟩
    intro l hl h
    have le : l.length = 0 := by simpa [← hl] using ht
    simp [List.length_eq_zero_iff.mp le,ht,eval,C12.Panels.cost,err,Original.Law.avg]
  have pos := Nat.pos_of_ne_zero ht
  obtain ⟨N,b,hn,hu,hlog,cover⟩ := tail_panel xs d hd dp pos
  obtain ⟨a,w,good⟩ := tuned_panel N xs.length b pos hn hu
  refine ⟨sample a (List.range xs.length) w,by simpa using full_sample a (List.range xs.length) w,?_⟩
  intro l hl h
  obtain ⟨i,hb⟩ := cover h
  have len : l.length = xs.length := by rw [← hl,List.length_map]
  have size : (indexed l).length = xs.length := by simp [indexed,len]
  have match_err := index_error l (b i) h (by
    intro j hj
    rw [hb j (by omega)]
    subst xs
    simp)
  have eq := sample_cost a (indexed l) w
  rw [index_map,index_labels,len] at eq
  have q := good (indexed l) size i
  rw [match_err] at q
  rw [eq]
  refine q.trans (Real.sqrt_le_sqrt ?_)
  rw [mul_assoc (8*(xs.length:ℝ))]
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

theorem grouped (xs : List X) (F : Finset X) (d : ℕ)
    (hd : Dim.HasDim predict (fun _ => True) d) (dp : 1 ≤ d) :
    ∃ D : Draw, ∀ l : List (X × Bool), l.map Prod.fst = xs →
      (∀ z, (play (D.tree z) (l.map Prod.snd)).length = l.length) ∧
      ∀ h : H, riskCost D l - err h l ≤
        Real.sqrt (8*(inPart F l).length*(F.card:ℝ)*Real.log 2) +
        Real.sqrt (8*(outPart F l).length*(d:ℝ)*Real.log (Real.exp 1*(outPart F l).length)) := by
  obtain ⟨L,hl,bl⟩ := head_draw (xs.filter (fun x => decide (x ∈ F))) F
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  obtain ⟨R,hr,br⟩ := tail_draw (xs.filter (fun x => decide (x ∉ F))) d hd dp
  refine ⟨joined F xs L R,?_⟩
  intro l e
  subst xs
  obtain ⟨a,b⟩ := part_maps F l
  have la := congrArg List.length a
  have lb := congrArg List.length b
  simp only [List.length_map] at la lb
  rw [← la] at hl
  rw [← lb] at hr
  obtain ⟨len,q⟩ := join_eval F l L R hl hr
  refine ⟨len,fun h => ?_⟩
  rw [q,← split_err F l h,add_sub_add_comm,la,lb]
  exact add_le_add (bl _ a h) (br _ b h)

end
end C12.Matrix.Ber
