import LeafTesting.LowerBound.BernoulliPool
import LeafTesting.UpperBound.CorMain

/- Adapt FixedAverage, Regret and RegretLower to Ber.predict.
   Keep the protocol, game space, mode restrictions and worst-case operator shared. -/
open MeasureTheory
noncomputable section
namespace C12.Matrix.Ber
open C12.Regret (Mode Risk Game Allows worst online_list lower error_le loss_eq)
open OrderPolicy
open Params Sampling Adaptive Protocol Empirical

private def labelList (xs is : List Nat) (r : Nat → Nat → Bool) :=
  is.flatMap (fun i ↦ (noiseList xs (fun _ ↦ 0)).map (labels (r i)))

private theorem labelSum (xs is : List Nat) (r : Nat → Nat → Bool) (f : (Nat → Bool) → Nat) :
    total (labelList xs is r) f = weighted is (fun _ ↦ 1)
      (fun i ↦ productSum xs (fun _ ↦ 0) (fun e ↦ f (labels (r i) e))) := by
  induction is with
  | nil => simp [total,labelList,weighted]
  | cons i is ih =>
    have a := noise_total xs (fun _ ↦ 0) (fun e ↦ f (labels (r i) e))
    simp only [total,labelList,weighted,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_map,Function.comp_def,List.map_cons,List.sum_cons,Nat.one_mul] at ih a ⊢
    rw [ih,a]

private theorem convert_rate {T k n V B L : Nat} (p : Ready T k n)
    (b : 512*B + 127*(n+1)*V ≤ 512*L) :
    (V:ℝ)*((127:ℝ)/8192*Real.sqrt ((T:ℝ)*k)) ≤ (L:ℝ) - B := by
  have h : 512*(B:ℝ) + 127*((n:ℝ)+1)*V ≤ 512*(L:ℝ) := by exact_mod_cast b
  have a := mul_le_mul_of_nonneg_left (real_rate p) (Nat.cast_nonneg (α := ℝ) V)
  linarith only [h,a]

theorem fixed_average (T : Nat) (ht : start ≤ T) :
    ∃ x : Nat → X, ∃ ys : List (Nat → Bool), ys ≠ [] ∧ ∀ π : Policy,
      (ys.length:ℝ) * ((127:ℝ)/8192*Real.sqrt ((T:ℝ)*(⌈Real.logb 4 (T:ℝ)⌉₊ : ℝ))) ≤
        rs ys (fun y ↦ (fixedLoss (List.range T) π y : ℝ) - Q predict x (List.range T) y) := by
  obtain ⟨k,n,p,big,q⟩ := selected T ht
  have tp : 0 < T := by have := p.large; omega
  have half := good_half p big (cols T) (indices_nd _) (indices_length _) (rows T)
    (indices_length _) (marks ht) (by
      intro i hi
      rw [matches_table ht i hi _ (fun _ h ↦ h)]
      exact q.density i hi)
  have pos : 0 < (draws (cols T) T).length := by
    rw [draws_length,cols,indices_length]; exact Nat.pow_pos (Nat.pow_pos tp)
  obtain ⟨l,hl,ok⟩ := find_ok (draws (cols T) T) (okList (rows T) (marks ht) (n/2)) (by omega)
  let xs := List.range T
  let x := point ht ∘ atPos l
  let r := fun i ↦ marks ht i ∘ atPos l
  let ys := labelList xs (rows T) r
  have recov : xs.map (atPos l) = l := by
    have a := rebuild l
    rwa [draw_length _ _ _ hl] at a
  have wm : weighted (rows T) (fun _ ↦ 1) (fun _ ↦ 1) = T^5 := by
    change total (rows T) (fun _ ↦ 1*1) = _
    rw [total_const,Nat.mul_one,rows,indices_length]
  have len : xs.length = T := List.length_range
  have size : ys.length = 4^T*T^5 := by
    have a := labelSum xs (rows T) r (fun _ ↦ 1)
    rw [total_const,Nat.mul_one] at a
    simp only [productSum_constant,len,Nat.mul_one] at a
    rw [weighted_const,wm] at a
    exact a
  refine ⟨x,ys,List.ne_nil_of_length_pos (by rw [size]; positivity),?_⟩
  intro π
  have b := fixed_pool xs (fun _ ↦ 0) π (rows T) (fun _ ↦ 1) r List.nodup_range
    n k (margin n) (T^5 / 4^(2*k)) p.hk (by
      intro i hi
      apply p.marks
      have m := (ok_marks p _ _ l ok).2 i hi
      rw [← recov] at m
      simpa only [hits,List.filter_map,List.length_map] using m) (by
      intro s sl ns sub
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
      unfold r
      rw [Nat.mul_comm, Columns.projected_tail]
      have inj := inj_of_map xs (atPos l) (by rw [recov]; exact (ok_marks p _ _ l ok).1)
      apply marks_tail ht q _ (by simpa) (Columns.project_nd _ _ inj s ns sub)
      intro j hj
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
      apply draw_subset _ _ l hl
      have h := List.mem_map_of_mem (f := atPos l) (sub hu)
      rwa [recov] at h)
  rw [wm,len] at b
  have qb : total ys (Q predict x xs) ≤ base xs (fun _ ↦ 0) (rows T) (fun _ ↦ 1) r := by
    rw [show ys = labelList xs (rows T) r from rfl,labelSum]
    apply weighted_mono
    intro i _
    apply Adaptive.mono
    intro e
    exact Q_le predict x xs (labels (r i) e) (target ht i)
  have eq : total ys (fixedLoss xs π) = risk xs (fun _ ↦ 0) π (rows T) (fun _ ↦ 1) r := by
    unfold ys
    rw [labelSum]
    simp only [fixedLoss_eq,risk]
  have a := tail_ratio T k (T^5) (T^5/4^(2*k)) (4^T) (by have := p.large; omega)
    p.hk p.hi (Nat.mul_div_le _ _)
  have u : 127*(n+1)*ys.length ≤
      256*(margin n*(4^T*T^5 - 4^(k-1)*(T^5/4^(2*k)*4^T))) := by
    rw [size]
    calc
      _ = (n+1)*(127*(T^5*4^T)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (show n+1 ≤ 2*margin n by unfold margin; omega) a
      _ = _ := by rw [show 256 = 2*128 from rfl]; ac_rfl
  have d := rs_diff ys (fixedLoss xs π) (Q predict x xs) 1
  simp only [div_one] at d
  rw [real_k p,d]
  apply convert_rate p
  rw [eq]
  omega


def single (T : Nat) (policy : List X → Policy) (g : Game) : ℝ :=
  (fixedLoss (List.range T) (policy ((List.range T).map g.1)) g.2 : ℝ) -
    Q predict g.1 (List.range T) g.2

def risks (m : Mode) (T : Nat) : Set Risk :=
  {f | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (rule : Learner Ω), Admissible rule ∧ (∀ ω, Allows m (rule ω)) ∧
    ∀ g, f g = ∫ ω, single T (rule ω) g ∂μ}

def value (m : Mode) (T : Nat) := sInf (worst '' risks m T)

theorem single_bounds (T : Nat) (policy : List X → Policy) (g : Game) :
    -(T:ℝ) ≤ single T policy g ∧ single T policy g ≤ (T:ℝ) := by
  let xs := List.range T
  let π := policy (xs.map g.1)
  have l : fixedLoss xs π g.2 ≤ T := by
    rw [loss_eq]
    exact (learner_le_fuel _ _ _ _ _ _).trans (Nat.le_of_eq (List.length_range))
  have q : Q predict g.1 xs g.2 ≤ T := (error_le _ _ _).trans (Nat.le_of_eq List.length_range)
  change -(T:ℝ) ≤ (fixedLoss xs π g.2:ℝ) - Q predict g.1 xs g.2 ∧
    (fixedLoss xs π g.2:ℝ) - Q predict g.1 xs g.2 ≤ T
  constructor
  · exact le_trans (neg_le_neg (Nat.cast_le.mpr q)) (by have := Nat.cast_nonneg (α := ℝ) (fixedLoss xs π g.2); linarith)
  · exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr l)

theorem single_int {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Nat) (rule : Learner Ω) (hr : Admissible rule) (g : Game) :
    Integrable (fun ω ↦ single T (rule ω) g) μ := by
  let xs := List.range T
  let π := fun ω ↦ rule ω (xs.map g.1)
  have m : Measurable (fun ω ↦ (fixedLoss xs (π ω) g.2 : ℝ)) := by
    simp only [loss_eq]
    have ops : EventOps (fun a : Ω → Prop ↦ MeasurableSet {ω | a ω}) :=
      ⟨MeasurableSet.univ,MeasurableSet.empty,fun a b ↦ a.inter b,fun a b ↦ a.union b⟩
    intro s _
    exact learner_preimage ops π (hr _) g.2 (fun _ ↦ 0) xs.length [] xs (fun j ↦ (j:ℝ) ∈ s)
  apply (integrable_const (μ := μ) (T:ℝ)).mono' ((m.sub measurable_const).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_le.mpr (single_bounds T (rule ω) g))




theorem risk_bounds {T : Nat} {m : Mode} {f : Risk} (h : f ∈ risks m T) (g : Game) :
    -(T:ℝ) ≤ f g ∧ f g ≤ T := by
  obtain ⟨Ω,ms,μ,prob,r,hr,_,eq⟩ := h
  rw [eq]
  have z := single_int μ T r hr g
  constructor
  · simpa using integral_mono (integrable_const (-(T:ℝ))) z
      (fun ω ↦ (single_bounds T (r ω) g).1)
  · simpa using integral_mono z (integrable_const (T:ℝ))
      (fun ω ↦ (single_bounds T (r ω) g).2)

theorem below_worst {T : Nat} {m : Mode} {f : Risk} (h : f ∈ risks m T) (g : Game) :
    f g ≤ worst f :=
  le_ciSup (show BddAbove (Set.range f) from ⟨(T:ℝ),by
    rintro _ ⟨x,rfl⟩; exact (risk_bounds h x).2⟩) g

theorem below_value {T : Nat} {m : Mode} {a : ℝ}
    (ne : (risks m T).Nonempty) (h : ∀ f ∈ risks m T, a ≤ worst f) :
    a ≤ value m T := by
  apply le_csInf (ne.image worst)
  rintro _ ⟨f,hf,rfl⟩
  exact h f hf

theorem value_le {T : Nat} {m : Mode} {f : Risk} (h : f ∈ risks m T) : value m T ≤ worst f := by
  have x : X := ⟨(start,1),le_rfl,by decide,by decide⟩
  apply csInf_le _ (Set.mem_image_of_mem _ h)
  refine ⟨-(T:ℝ),?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact (risk_bounds hg (fun _ ↦ x,fun _ ↦ false)).1.trans (below_worst hg _)

theorem order {T : Nat} {m u : Mode}
    (inc : ∀ π, Allows u π → Allows m π) (ne : (risks u T).Nonempty) :
    value m T ≤ value u T := by
  apply below_value ne
  rintro f ⟨Ω,ms,μ,prob,r,hr,h,e⟩
  exact value_le (m := m) ⟨Ω,ms,μ,prob,r,hr,fun ω ↦ inc _ (h ω),e⟩


theorem fixed_risk (T : Nat) (ht : start ≤ T) (f : Risk) (hf : f ∈ risks .pool T) :
    lower T ≤ worst f := by
  obtain ⟨x,ys,ne,avg⟩ := fixed_average T ht
  obtain ⟨Ω,ms,μ,prob,rule,hr,allow,risk⟩ := hf
  obtain ⟨y,_,h⟩ := extract_mean μ ys ne (fun y ω ↦ single T (rule ω) (x,y))
    (fun y ↦ single_int μ T rule hr (x,y)) (lower T)
    (fun ω ↦ avg (rule ω ((List.range T).map x)))
  have mem : f ∈ risks .pool T := ⟨Ω,ms,μ,prob,rule,hr,allow,risk⟩
  apply le_trans _ (below_worst mem (x,y))
  rwa [risk]

theorem transfer {m u : Mode} {T : Nat} (inc : ∀ π, Allows u π → Allows m π)
    (ne : (risks u T).Nonempty) : (risks m T).Nonempty := by
  obtain ⟨f,Ω,ms,μ,prob,rule,hr,allow,e⟩ := ne
  exact ⟨f,Ω,ms,μ,prob,rule,hr,fun ω ↦ inc _ (allow ω),e⟩

theorem lower_chain (T : Nat) (ht : start ≤ T) (a : ℝ)
    (upper : ∃ f ∈ risks .online T, ∀ g, f g ≤ a) :
    lower T ≤ value .pool T ∧ value .pool T ≤ value .list T ∧
      value .list T ≤ value .online T ∧ value .online T ≤ a := by
  obtain ⟨f,hf,b⟩ := upper
  have ne : (risks .online T).Nonempty := ⟨f,hf⟩
  have nl := transfer online_list ne
  have inc : ∀ π, Allows .list π → Allows .pool π := fun _ _ ↦ True.intro
  have np := transfer inc nl
  let x : X := ⟨(start,1),le_rfl,by decide,by decide⟩
  let _ : Nonempty Game := ⟨fun _ ↦ x,fun _ ↦ false⟩
  exact ⟨below_value np (fixed_risk T ht),order inc nl,order online_list ne,
    (value_le hf).trans (ciSup_le b)⟩

end C12.Matrix.Ber
