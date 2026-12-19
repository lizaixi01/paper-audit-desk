import Mathlib
import Audit.A7056

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8331

open Audit.A7056

open Filter Topology MeasureTheory
open scoped Interval

-- Two endpoint estimates. Words with a nonzero letter gain a
-- factor of t at the left endpoint. The loss at the right endpoint
-- allows inner letters to equal the final argument.
variable {Y b x a : ℝ} {L : List ℝ} {F : ℝ → ℝ}

def safe (Y a : ℝ) := a≤0 ∨ Y ≤ a
def zeros (L : List ℝ) := ∀ a∈L, a=0
def loose (Y : ℝ) (F : ℝ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t∈Set.Ioo 0 Y, ‖F t‖ ≤ C/(Real.sqrt t*Real.sqrt (Y-t))
def tight (Y : ℝ) (F : ℝ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t∈Set.Ioo 0 Y, ‖F t‖ ≤ C*Real.sqrt t/Real.sqrt (Y-t)

theorem tightLoose (p : 0 < Y) (h : tight Y F) : loose Y F := by
  obtain ⟨C,pc,le⟩ := h
  refine ⟨C*Y,by positivity,?_⟩
  intro t ht
  obtain ⟨l,r⟩ := ht
  have d := sub_pos.mpr r
  apply (le t ⟨l,r⟩).trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left r.le pc,
    congrArg (fun u => C*u) (Real.sq_sqrt l.le)]

theorem zeroWord (h : zeros L) (t : ℝ) :
    H L t=Real.log t^L.length/L.length.factorial := by
  cases L with
  | nil => simp [H]
  | cons a L =>
    have all : (a::L).all (fun m => m==0)=true :=
      List.all_eq_true.mpr fun i hi => beq_iff_eq.mpr (h i hi)
    rw [H,ite_eq_left all,List.length_cons]

theorem zerosLoose (p : 0 < Y) (h : zeros L) : loose Y (H L) := by
  let n := L.length
  refine ⟨2^n * (1+Y) * Real.sqrt Y,by positivity,?_⟩
  intro t ht
  obtain ⟨lo,hi⟩ := ht
  have d := sub_pos.mpr hi
  have expBound : Real.exp (|Real.log t|/2)*Real.sqrt t ≤ 1+Y := by
    rw [Real.exp_half]
    rcases le_total 1 t with up|down
    · rw [abs_of_nonneg (Real.log_nonneg up),Real.exp_log lo,Real.mul_self_sqrt lo.le]
      linarith
    · rw [abs_of_nonpos (Real.log_nonpos lo.le down),Real.exp_neg,Real.exp_log lo,
        Real.sqrt_inv,inv_mul_cancel₀ (by positivity)]
      linarith
  have bound : ‖H L t‖ ≤ 2^n*Real.exp (|Real.log t|/2) := by
    rw [zeroWord h,Real.norm_eq_abs,abs_div,abs_pow,abs_of_nonneg
      (Nat.cast_nonneg _ : 0 ≤ (L.length.factorial:ℝ))]
    have le := Real.pow_div_factorial_le_exp (|Real.log t|/2) (by positivity) n
    apply le_trans _ (mul_le_mul_of_nonneg_left le (show 0 ≤ (2:ℝ)^n by positivity))
    rw [div_pow]
    unfold n
    exact le_of_eq (by field_simp)
  apply (le_div_iff₀ (by positivity)).mpr
  rw [←mul_assoc]
  have first : ‖H L t‖*Real.sqrt t ≤ 2^n*(1+Y) := by
    apply (mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left expBound (by positivity)
  exact mul_le_mul first (Real.sqrt_le_sqrt (sub_le_self _ lo.le)) (by positivity) (by positivity)

noncomputable def weight (Y t : ℝ) := 1/(Real.sqrt t*Real.sqrt (Y-t)*(Y-t))
noncomputable def envelope (Y t : ℝ) := 2/Y*(Real.sqrt t/Real.sqrt (Y-t))

theorem derivativeEnvelope {t : ℝ} (ht : t∈Set.Ioo 0 Y) :
    HasDerivAt (envelope Y) (weight Y t) t := by
  obtain ⟨p,q⟩ := ht
  have d := sub_pos.mpr q
  have py := p.trans q
  have a : HasDerivAt (fun u : ℝ => Real.sqrt u) (1/(2*Real.sqrt t)) t :=
    (hasDerivAt_id' t).sqrt p.ne'
  have b : HasDerivAt (fun u : ℝ => Real.sqrt (Y-u)) (-1/(2*Real.sqrt (Y-t))) t :=
    ((hasDerivAt_id' t).const_sub Y).sqrt d.ne'
  convert (a.div b (ne_of_gt (Real.sqrt_pos.mpr d))).const_mul (2/Y) using 1
  · rfl
  unfold weight
  field_simp
  nlinarith [Real.sq_sqrt p.le,Real.sq_sqrt d.le]

theorem dominated {F G : ℝ → ℝ} (le : a≤b) (cont : ContinuousOn F (Set.Ioo a b))
    (g : IntervalIntegrable G volume a b) (bound : ∀ t∈Set.Ioo a b, ‖F t‖ ≤ G t) :
    IntervalIntegrable F volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le le] at g ⊢
  apply Integrable.mono' g (cont.aestronglyMeasurable measurableSet_Ioo)
  exact (ae_restrict_mem measurableSet_Ioo).mono bound

theorem rootInvInt (a b : ℝ) (lo : 0≤a) (le : a≤b) :
    IntervalIntegrable (fun t => 1/Real.sqrt t) volume a b := by
  apply dominated le _ (intervalIntegral.intervalIntegrable_rpow' (show -1 < -(1/2:ℝ) by norm_num))
  · intro t ht
    have p := lo.trans ht.1.le
    rw [Real.rpow_neg p,←Real.sqrt_eq_rpow,Real.norm_of_nonneg (by positivity),one_div]
  · exact continuousOn_const.div continuousOn_id.sqrt
      (fun _ h => (Real.sqrt_pos.mpr (lo.trans_lt h.1)).ne')

theorem weightInt (pos : 0 < x) (lt : x < Y) : IntervalIntegrable (weight Y) volume 0 x := by
  have c : ContinuousOn (fun t => 1/(Real.sqrt (Y-t)*(Y-t))) [[0,x]] := by
    rw [Set.uIcc_of_le pos.le]
    have h : ContinuousOn (fun t : ℝ => Y-t) (Set.Icc 0 x) := continuousOn_const.sub continuousOn_id
    refine continuousOn_const.div (h.sqrt.mul h) ?_
    intro t ht
    have d := sub_pos.mpr (ht.2.trans_lt lt)
    exact mul_ne_zero (Real.sqrt_pos.mpr d).ne' d.ne'
  have h := (rootInvInt 0 x le_rfl pos.le).mul_continuousOn c
  convert h using 1
  funext t
  unfold weight
  rw [div_mul_div_comm,one_mul,mul_assoc]

theorem weightTotal (pos : 0 < x) (lt : x < Y) :
    (∫ t in (0:ℝ)..x, weight Y t) = envelope Y x := by
  have cont : ContinuousOn (envelope Y) (Set.Icc 0 x) := by
    apply continuousOn_const.mul
    apply continuousOn_id.sqrt.div
    · exact (continuousOn_const.sub continuousOn_id).sqrt
    · intro t ht
      exact (Real.sqrt_pos.mpr (sub_pos.mpr (ht.2.trans_lt lt))).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pos.le cont
    (fun _ ht => derivativeEnvelope ⟨ht.1,ht.2.trans lt⟩) (weightInt pos lt)]
  simp [envelope]

theorem looseInt (p : 0 < Y) (cont : ContinuousOn F (Set.Ioo 0 Y)) (h : loose Y F) :
    IntervalIntegrable F volume 0 Y := by
  obtain ⟨C,_,bound⟩ := h
  apply dominated p.le cont _ bound
  have left : ContinuousOn (fun t => C/Real.sqrt (Y-t)) [[0,Y/2]] := by
    rw [Set.uIcc_of_le (half_pos p).le]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id).sqrt
      (fun t ht => (Real.sqrt_pos.mpr (sub_pos.mpr (ht.2.trans_lt (half_lt_self p)))).ne')
  have right : ContinuousOn (fun t => C/Real.sqrt t) [[Y/2,Y]] := by
    rw [Set.uIcc_of_le (half_lt_self p).le]
    exact continuousOn_const.div continuousOn_id.sqrt
      (fun t ht => (Real.sqrt_pos.mpr ((half_pos p).trans_le ht.1)).ne')
  apply IntervalIntegrable.trans (b:=Y/2)
  · convert (rootInvInt 0 (Y/2) le_rfl (half_pos p).le).mul_continuousOn left using 1
    funext;ring
  · have r := (rootInvInt 0 (Y/2) le_rfl (half_pos p).le).comp_sub_left Y
    rw [sub_zero,show Y-Y/2=Y/2 by ring] at r
    convert r.symm.continuousOn_mul right using 1
    funext;ring

theorem primitiveCont (p : 0 < x) (h : IntervalIntegrable F volume 0 x) :
    ContinuousOn (fun y => ∫ t in (0:ℝ)..y, F t) (Set.Icc 0 x) := by
  have ok : IntegrableOn F [[0,x]] volume := by
    rw [Set.uIcc_of_le p.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le p.le).mp h
  simpa only [Set.uIcc_of_le p.le] using intervalIntegral.continuousOn_primitive_interval ok

noncomputable def kernel (a : ℝ) (L : List ℝ) (t : ℝ) := Hf a t*H L t

def majorized (Y : ℝ) (F : ℝ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t∈Set.Ioo 0 Y, ‖F t‖ ≤ C*weight Y t

theorem bigger (p : 0 < Y) (h : loose Y F) : majorized Y F := by
  obtain ⟨C,pos,le⟩ := h
  refine ⟨C*Y,by positivity,?_⟩
  intro t ht
  have a := ht.1
  have b := sub_pos.mpr ht.2
  apply (le t ht).trans
  unfold weight
  field_simp
  nlinarith

theorem fCont (s : safe Y a) : ContinuousOn (Hf a) (Set.Ioo 0 Y) := by
  unfold Hf
  split
  · exact continuousOn_const.div continuousOn_id (fun _ ht => ht.1.ne')
  split
  · rename_i pa
    have up := Or.resolve_left s pa.not_ge
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun _ ht => (sub_pos.mpr (ht.2.trans_le up)).ne')
  · rename_i na
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun _ ht => (add_pos_of_nonneg_of_pos (neg_nonneg.mpr (le_of_not_gt na)) ht.1).ne')

theorem fBound (s : safe Y a) (ne : a≠Y) (nz : a≠0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t∈Set.Ioo 0 Y, ‖Hf a t‖ ≤ M := by
  rcases s with low|high
  · have neg := lt_of_le_of_ne low nz
    have := neg_pos.mpr neg
    refine ⟨1/(-a),by positivity,?_⟩
    intro t ht
    have pos : 0 < -a+t := by linarith [ht.1]
    rw [Hf,ite_eq_right nz,ite_eq_right neg.not_gt,Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [ht.1])
  · have strict := lt_of_le_of_ne high ne.symm
    have diff := sub_pos.mpr strict
    refine ⟨1/(a-Y),by positivity,?_⟩
    intro t ht
    have pos : 0 < a-t := by linarith [ht.2]
    rw [Hf,ite_eq_right nz,ite_eq_left (by linarith [ht.1]),Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one diff (by linarith [ht.2])

theorem kernelLoose (s : safe Y a) (ne : a≠Y)
    (weak : loose Y (H L)) (strong : ¬zeros L → tight Y (H L))
    (mixed : ¬zeros (a::L)) : loose Y (kernel a L) := by
  by_cases z : a=0
  · subst a
    obtain ⟨C,p,le⟩ := strong (fun h => mixed (by simpa [zeros] using h))
    refine ⟨C,p,?_⟩
    intro t ht
    have l := ht.1
    have r := sub_pos.mpr ht.2
    rw [kernel,norm_mul,Hf,ite_eq_left rfl,Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left (le t ht) (by positivity : 0 ≤ 1/t)).trans_eq
    field_simp
    nlinarith [congrArg (fun z => C*z) (Real.sq_sqrt l.le)]
  · obtain ⟨M,m,bound⟩ := fBound s ne z
    obtain ⟨C,p,le⟩ := weak
    refine ⟨M*C,by positivity,?_⟩
    intro t ht
    rw [kernel,norm_mul,mul_div_assoc]
    exact mul_le_mul (bound t ht) (le t ht) (norm_nonneg _) m

theorem kernelBig (p : 0 < Y) (s : safe Y a)
    (weak : loose Y (H L)) (strong : ¬zeros L → tight Y (H L))
    (mixed : ¬zeros (a::L)) : majorized Y (kernel a L) := by
  by_cases eq : a=Y
  · subst a
    obtain ⟨C,pC,le⟩ := weak
    refine ⟨C,pC,?_⟩
    intro t ht
    have l := ht.1
    have r := sub_pos.mpr ht.2
    rw [kernel,norm_mul,Hf,ite_eq_right p.ne',ite_eq_left p,Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left (le t ht) (by positivity : 0 ≤ 1/(Y-t))).trans_eq
    unfold weight
    field_simp
  · exact bigger p (kernelLoose s eq weak strong mixed)

theorem integrated (p : 0 < Y) (cont : ContinuousOn F (Set.Ioo 0 Y)) (h : majorized Y F) :
    let f := fun y => ∫ t in (0:ℝ)..y, F t
    ContinuousOn f (Set.Ioo 0 Y) ∧ tight Y f := by
  obtain ⟨C,pc,le⟩ := h
  have piece (y) (hy : y∈Set.Ioo 0 Y) : IntervalIntegrable F volume 0 y := by
    have sub := Set.Ioo_subset_Ioo (le_refl (0:ℝ)) hy.2.le
    exact dominated hy.1.le (cont.mono sub) ((weightInt hy.1 hy.2).const_mul C)
      (fun _ ht => le _ (sub ht))
  constructor
  · intro t ht
    obtain ⟨y,ty,yy⟩ := exists_between ht.2
    have py := ht.1.trans ty
    exact ((primitiveCont py (piece y ⟨py,yy⟩)).continuousAt
      (Icc_mem_nhds ht.1 ty)).continuousWithinAt
  · refine ⟨C*2/Y,by positivity,?_⟩
    intro t ht
    have bound := intervalIntegral.norm_integral_le_of_norm_le ht.1.le
      (f:=F) (g:=fun u => C*weight Y u)
      (Eventually.of_forall fun u hu => le _ ⟨hu.1,hu.2.trans_lt ht.2⟩)
      ((weightInt ht.1 ht.2).const_mul C)
    rw [intervalIntegral.integral_const_mul,weightTotal ht.1 ht.2,envelope] at bound
    exact bound.trans_eq (by ring)

theorem integralWord (mixed : ¬zeros (a::L)) :
    H (a::L) = fun y => ∫ t in (0:ℝ)..y, kernel a L t := by
  have no : ¬(a::L).all (fun m => m==0)=true := by
    simpa only [zeros,List.all_eq_true,beq_iff_eq] using mixed
  funext y
  rw [H,ite_eq_right no]
  rfl

theorem growth (p : 0 < Y) (s : ∀ a∈L, safe Y a) :
    ContinuousOn (H L) (Set.Ioo 0 Y) ∧ loose Y (H L) ∧ (¬zeros L → tight Y (H L)) := by
  induction L with
  | nil =>
    exact ⟨by simp [H,continuousOn_const],zerosLoose p (by simp [zeros]),
      fun h => (h (by simp [zeros])).elim⟩
  | cons a L ih =>
    by_cases all : zeros (a::L)
    · refine ⟨?_,zerosLoose p all,fun h => (h all).elim⟩
      rw [funext (zeroWord all)]
      have cc : ContinuousOn Real.log (Set.Ioo 0 Y) :=
        continuousOn_id.log (fun _ ht => ht.1.ne')
      exact (cc.pow _).div_const _
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp s
    obtain ⟨cont,weak,strong⟩ := ih tail
    obtain ⟨c,t⟩ := integrated p ((fCont head).mul cont) (kernelBig p head weak strong all)
    rw [integralWord all]
    exact ⟨c,tightLoose p t,fun _ => t⟩

-- A singularity in an inner letter at the right endpoint is
-- permitted. Only the initial letter has to be regular there.
theorem endpointInt (p : 0 < Y) (head : safe Y a) (tail : ∀ z∈L, safe Y z)
    (ne : a≠Y) (mixed : ¬zeros (a::L)) :
    IntervalIntegrable (kernel a L) volume 0 Y := by
  obtain ⟨cont,weak,strong⟩ := growth p tail
  exact looseInt p ((fCont head).mul cont) (kernelLoose head ne weak strong mixed)

theorem zerosDerivative (h : zeros L) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (H (0::L)) (kernel 0 L t) t := by
  have all : zeros (0::L) := by simpa [zeros] using h
  rw [funext (zeroWord all),List.length_cons]
  convert ((Real.hasDerivAt_log ht.ne').pow (L.length+1)).div_const
    ((Nat.factorial (L.length+1)):ℝ) using 1
  rw [kernel,Hf,ite_eq_left rfl,zeroWord h,Nat.factorial_succ,Nat.add_sub_cancel]
  push_cast
  field_simp

theorem splitZero (h : zeros L) (p : 0 < b) (le : b ≤ Y) :
    H (0::L) Y=H (0::L) b+∫ t in b..Y, kernel 0 L t := by
  have logCont : ContinuousOn Real.log (Set.Icc b Y) :=
    continuousOn_id.log (fun t ht => (p.trans_le ht.1).ne')
  have all : zeros (0::L) := by simpa [zeros] using h
  have main : ContinuousOn (H (0::L)) (Set.Icc b Y) := by
    rw [funext (zeroWord all)]
    exact (logCont.pow _).div_const _
  have c : ContinuousOn (kernel 0 L) (Set.Icc b Y) := by
    have a : ContinuousOn (Hf 0) (Set.Icc b Y) := by
      unfold Hf
      simp only [ite_true]
      exact continuousOn_const.div continuousOn_id (fun t ht => (p.trans_le ht.1).ne')
    unfold kernel
    rw [funext (zeroWord h)]
    exact a.mul ((logCont.pow _).div_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le le main
    (fun _ ht => zerosDerivative h (p.trans ht.1)) (c.intervalIntegrable_of_Icc le)]
  ring

theorem splitWord (p : 0 < b) (le : b ≤ Y) (head : safe Y a)
    (tail : ∀ z∈L, safe Y z) (ne : a≠Y) :
    H (a::L) Y=H (a::L) b+∫ t in b..Y, kernel a L t := by
  by_cases all : zeros (a::L)
  · have z := all a (by simp)
    subst a
    exact splitZero (fun z hz => all z (by simp [hz])) p le
  have py := p.trans_le le
  have int := endpointInt py head tail ne all
  have left : IntervalIntegrable (kernel a L) volume 0 b :=
    int.mono_set (by
      rw [Set.uIcc_of_le p.le,Set.uIcc_of_le py.le]
      exact Set.Icc_subset_Icc le_rfl le)
  have right : IntervalIntegrable (kernel a L) volume b Y :=
    int.mono_set (by
      rw [Set.uIcc_of_le le,Set.uIcc_of_le py.le]
      exact Set.Icc_subset_Icc p.le le_rfl)
  rw [integralWord all]
  exact (intervalIntegral.integral_add_adjacent_intervals left right).symm

theorem shiftSafe (p : 0 < b) (q : 0 < x) (s : safe (x+b) a) :
    safe x (a-b) ∧ a-b≠0 := by
  rcases s with low|high
  · exact ⟨Or.inl (by linarith),by linarith⟩
  · exact ⟨Or.inr (by linarith),by linarith⟩

theorem moveKernel (p : 0 < b) (q : 0 < x) (s : safe (x+b) a) (t : ℝ) :
    Hf a (t+b)=Hf (a-b) t := by
  have ne := (shiftSafe p q s).2
  rcases s with low|high
  · rw [Hf,Hf,ite_eq_right ne,ite_eq_right (show ¬0 < a-b by linarith),ite_eq_right low.not_gt]
    split
    · rename_i e;subst a;ring
    · ring
  · have pos : 0 < a := by linarith
    rw [Hf,Hf,ite_eq_right pos.ne',ite_eq_left pos,ite_eq_right ne,
      ite_eq_left (show 0 < a-b by linarith)]
    ring

theorem translated (p : 0 < b) (q : 0 < x)
    (safeAll : ∀ z∈L, safe (x+b) z) (start : ∀ a R, L=a::R → a≠x+b) :
    H L (x+b) = ∑ j∈Finset.range (L.length+1),
      H ((L.take j).map (fun a => a-b)) x * H (L.drop j) b := by
  induction L generalizing x with
  | nil => simp [H]
  | cons a L ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp safeAll
    have ne := start a L rfl
    let W (j : ℕ) := (L.take j).map (fun z => z-b)
    let f (j : ℕ) (u : ℝ) := kernel (a-b) (W j) u * H (L.drop j) b
    have mixed (j) : ¬zeros ((a-b)::W j) :=
      fun all => (shiftSafe p q head).2 (all _ (by simp))
    have left (j) : IntervalIntegrable (kernel (a-b) (W j)) volume 0 x := by
      refine endpointInt q (shiftSafe p q head).1 ?_ (by intro h;apply ne;linarith) (mixed j)
      intro z hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      exact (shiftSafe p q (tail v (List.mem_of_mem_take hv))).1
    have integrable (j) (_ : j∈Finset.range (L.length+1)) : IntervalIntegrable (f j) volume 0 x :=
      (left j).mul_const _
    have point (u : ℝ) (hu : u∈Set.Ioo 0 x) :
        kernel a L (u+b) = ∑ j∈Finset.range (L.length+1), f j u := by
      have sub (z) (hz : z∈L) : safe (u+b) z := by
        rcases tail z hz with low|high
        · exact Or.inl low
        · exact Or.inr (by linarith [hu.2])
      have first (z R) (e : L=z::R) : z≠u+b := by
        rcases tail z (by rw [e];simp) with low|high <;> linarith [hu.1,hu.2]
      rw [kernel,moveKernel p q head,ih hu.1 sub first,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    have eq : (∫ t in b..x+b, kernel a L t) =
        ∫ u in (0:ℝ)..x, ∑ j∈Finset.range (L.length+1), f j u := by
      have h := intervalIntegral.integral_comp_add_right (kernel a L) (a:=0) (b:=x) b
      rw [zero_add] at h
      rw [←h]
      apply intervalIntegral.integral_congr_uIoo
      rw [Set.uIoo_of_le q.le]
      exact fun _ hu => point _ hu
    rw [splitWord p (show b ≤ x+b by linarith) head tail ne,eq,
      intervalIntegral.integral_finsetSum integrable,List.length_cons,Finset.sum_range_succ' (n:=L.length+1),
      add_comm (H (a::L) b)]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro j _
      rw [List.take_succ_cons,List.drop_succ_cons,List.map_cons,integralWord (mixed j)]
      exact intervalIntegral.integral_mul_const _ _
    · simp [H]

theorem qBound (h : a∈L) (p : 0 < a) : Audit.A7056.q L ≤ ENNReal.ofReal a := by
  induction L with
  | nil => simp at h
  | cons z L ih =>
    have e : Audit.A7056.q (z::L)=if 0 < z then
        min (ENNReal.ofReal z) (Audit.A7056.q L) else Audit.A7056.q L := rfl
    rw [e]
    rcases List.mem_cons.mp h with rfl|inL
    · rw [ite_eq_left p];exact min_le_left _ _
    split
    · exact (min_le_right _ _).trans (ih inL)
    · exact ih inL

theorem ordinaryDomain (no : ∀ j : ℕ, ¬is10s (L.drop j)) (d : HDefined L Y) :
    (∀ a∈L, safe Y a) ∧ ∀ a R, L=a::R → a≠Y := by
  have main : ENNReal.ofReal Y ≤ Audit.A7056.q L ∧
      (ENNReal.ofReal Y=Audit.A7056.q L →
        ∀ a R, L=a::R → ENNReal.ofReal a ≠ Audit.A7056.q L) := by
    rcases d.2 with lt|⟨eq,h⟩|⟨p,zs,eq,h,_⟩
    · exact ⟨lt.le,fun eq => (lt.ne eq).elim⟩
    · exact ⟨eq.le,fun _ => h⟩
    · exfalso
      apply no p.length
      rw [eq,List.drop_left,is10s,List.length_cons,Nat.add_sub_cancel]
      exact congrArg (fun w : List ℝ => 1::w) (List.eq_replicate_iff.mpr ⟨rfl,h⟩)
  constructor
  · intro a mem
    rcases le_or_gt a 0 with l|r
    · exact Or.inl l
    · exact Or.inr ((ENNReal.ofReal_le_ofReal_iff r.le).mp (main.1.trans (qBound mem r)))
  · intro a R e same
    subst a
    have eq := le_antisymm main.1 (qBound (by rw [e];simp) d.1)
    exact (main.2 eq _ _ e) eq

theorem prove_claim_9 : Audit.A7056.claim_9 := by
  intro a L b x p _ _ no q d
  obtain ⟨all,start⟩ := ordinaryDomain no d
  have eq := translated p q all start
  rw [Finset.sum_range_succ,List.take_length,List.drop_length,H,mul_one] at eq
  exact eq

end Sub.S8331
