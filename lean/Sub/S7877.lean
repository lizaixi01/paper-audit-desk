import Mathlib
import Audit.A4055

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7877

open Audit.A4055 MeasureTheory ProbabilityTheory Finset Filter Real
open scoped RealInnerProductSpace
variable {n : ℕ} {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}

-- Centered exponential domination, used for projections of each increment.
theorem expSlack (x : ℝ) : exp x ≤ x + exp (3*x^2/4) := by
  let F := fun z : ℝ => (exp z-z) * exp (-(3*z^2/4))
  have d (z : ℝ) : HasDerivAt F
      (((1-3*z/2)*exp z-1+3*z^2/2) * exp (-(3*z^2/4))) z := by
    have h := ((hasDerivAt_exp z).sub (hasDerivAt_id' z)).mul
      ((((((hasDerivAt_id' z).pow 2).const_mul 3).div_const 4).neg).exp)
    convert h using 1
    simp only [Pi.sub_apply,Pi.neg_apply,Pi.pow_apply]
    ring
  have cont : Continuous F := continuous_iff_continuousAt.mpr (fun z => (d z).continuousAt)
  have negPart : MonotoneOn F (Set.Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic _) cont.continuousOn
      (fun z _ => (d z).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have le : z ≤ 0 := interior_subset hz
    rw [(d z).deriv]
    apply mul_nonneg _ (exp_pos _).le
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp z) (show 0 ≤ 1-3*z/2 by linarith)]
  have posPart : AntitoneOn F (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) cont.continuousOn
      (fun z _ => (d z).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have ge : 0 ≤ z := interior_subset hz
    rw [(d z).deriv]
    apply mul_nonpos_of_nonpos_of_nonneg _ (exp_pos _).le
    rcases le_or_gt (1-3*z/2) 0 with big|small
    · linarith [mul_le_mul_of_nonpos_left (add_one_le_exp z) big]
    have aux : (1-z)*exp z ≤ 1 := by
      have bd := mul_le_mul_of_nonneg_right (add_one_le_exp (-z)) (exp_pos z).le
      rw [←exp_add,neg_add_cancel,exp_zero] at bd
      linarith
    apply nonpos_of_mul_nonpos_right _ (by linarith : 0 < 1-z)
    linarith [mul_le_mul_of_nonneg_left aux small.le,mul_nonneg ge (sq_nonneg (z-1/2))]
  have le : F x ≤ F 0 := by
    rcases le_total x 0 with h|h
    · exact negPart h (by simp) h
    · exact posPart (by simp) h h
  have bound : (exp x-x) * exp (-(3*x^2/4)) ≤ 1 := by simpa [F] using le
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at bound
  linarith

noncomputable def frac (c : ℝ) := min (3*c/4) 1
noncomputable def coeff (c : ℝ) := if 3*c/4 ≤ 1 then exp (-c) else 0

theorem expConvex (a b p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
    exp ((1-p)*a+p*b) ≤ (1-p)*exp a+p*exp b :=
  convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b) (sub_nonneg.mpr hi) lo (by ring)

theorem scalarControl {c z r : ℝ} (nn : 0 ≤ c) (h : z^2 ≤ c*r) :
    exp (z-c) ≤ 1 + frac c * (exp (r-1)-1) + coeff c * z := by
  by_cases le : 3*c/4 ≤ 1
  · rw [frac,min_eq_left le,coeff,ite_eq_left le]
    have aux : exp (3*z^2/4-c) ≤ (1-3*c/4)*exp 0 + (3*c/4)*exp (r-1) := by
      refine le_trans (exp_le_exp.mpr ?_) (expConvex 0 (r-1) _ (by positivity) le)
      linarith
    rw [exp_zero,exp_sub] at aux
    rw [exp_sub,exp_neg]
    have bound := div_le_div_of_nonneg_right (expSlack z) (exp_pos c).le
    rw [add_div,div_eq_mul_inv z] at bound
    linarith
  · rw [frac,min_eq_right (not_le.mp le).le,coeff,ite_eq_right le,zero_mul,add_zero,one_mul,
      add_sub_cancel]
    apply exp_le_exp.mpr
    have pos : 0 < c := by linarith
    have hh : z ≤ r+c/4 := by
      apply le_of_mul_le_mul_left _ pos
      nlinarith [sq_nonneg (z-c/2)]
    linarith

noncomputable def lam (p : ℝ) := 2*p/(1-p)
noncomputable def cost (p : ℝ) (v : AuditE n) := (lam p * ‖v‖)^2
noncomputable def weight (p : ℝ) (v : AuditE n) :=
  ((1-p) * frac (cost p v) + p) / exp 1
noncomputable def slopeW (p : ℝ) (v : AuditE n) :=
  (1-p) * coeff (cost p v) * lam p

theorem weights {p : ℝ} (hp : 0 < p) (lt : p < 1) (v : AuditE n) :
    0 ≤ weight p v ∧ weight p v ≤ 1 ∧ 0 ≤ slopeW p v ∧ slopeW p v ≤ lam p := by
  let c := cost p v
  have nn : 0 ≤ c := sq_nonneg _
  have h : 0 ≤ 1-p := sub_nonneg.mpr lt.le
  have e : coeff c ≤ 1 := by
    unfold coeff
    split
    · exact exp_le_one_iff.mpr (by linarith)
    · norm_num
  have d : 0 ≤ coeff c := by unfold coeff;split <;> positivity
  have b : 0 ≤ lam p := div_nonneg (by positivity) h
  have a : 0 ≤ frac c := le_min (by positivity) zero_le_one
  refine ⟨div_nonneg (add_nonneg (mul_nonneg h a) hp.le) (exp_pos _).le,?_,
    mul_nonneg (mul_nonneg h d) b,?_⟩
  · apply (div_le_iff₀ (exp_pos _)).mpr
    have le : frac c ≤ 1 := min_le_right _ _
    change (1-p)*frac c+p ≤ _
    linarith [mul_le_mul_of_nonneg_left le h,add_one_le_exp 1]
  · exact mul_le_of_le_one_left b (by
      change (1-p)*coeff c ≤ 1
      linarith [mul_le_mul_of_nonneg_left e h])

theorem oneStep {p a s t : ℝ} (hp : 0 < p) (lt : p < 1)
    (gap : (1-p)*(lam p)^2 ≤ a-p) (advance : p ≤ t-s) (v x : AuditE n) :
    exp (p*‖v+x‖^2-t) ≤ exp (a*‖v‖^2-s) *
      (1 + weight p v * (exp (‖x‖^2) - exp 1) + slopeW p v * ⟪v,x⟫) := by
  let z := lam p * ⟪v,x⟫
  let c := cost p v
  let r := ‖x‖^2
  have h : z^2 ≤ c*r := by
    have cs := abs_real_inner_le_norm v x
    have sq := pow_le_pow_left₀ (abs_nonneg _) cs 2
    rw [sq_abs,mul_pow] at sq
    dsimp [z,c,r,cost]
    rw [mul_pow,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left sq (sq_nonneg _)
  have eq : (1-p)*lam p = 2*p := by
    unfold lam
    field_simp
  have bd : p*‖v+x‖^2-t ≤ (a*‖v‖^2-s)+((1-p)*(z-c)+p*(r-1)) := by
    rw [norm_add_sq_real]
    unfold z c cost r
    linarith only [advance,mul_le_mul_of_nonneg_right gap (sq_nonneg ‖v‖),
      congrArg (· * ⟪v,x⟫) eq]
  apply le_trans (exp_le_exp.mpr bd)
  rw [exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply le_trans (expConvex _ _ _ hp.le lt.le)
  have e := scalarControl (show 0 ≤ c from sq_nonneg _) h
  have w := mul_le_mul_of_nonneg_left e (sub_nonneg.mpr lt.le)
  rw [exp_sub r] at w ⊢
  change _ ≤ 1 + ((1-p)*frac c+p)/exp 1*(exp r - exp 1) +
    ((1-p)*coeff c*lam p)*⟪v,x⟫
  apply le_trans (add_le_add w (le_refl (p*(exp r/exp 1))))
  apply le_of_eq
  unfold z
  field_simp
  ring

-- Cap the exponential before integration. Once the cap is active we need
-- no compensator. The two predictable coefficients are uniformly bounded.
noncomputable def capital (a s C : ℝ) (v : AuditE n) := min C (exp (a*‖v‖^2-s))
noncomputable def stake (a s C : ℝ) (v : AuditE n) :=
  if exp (a*‖v‖^2-s) ≤ C then exp (a*‖v‖^2-s) else 0

theorem capitalMeas (a s C : ℝ) : Measurable (capital (n:=n) a s C) := by
  unfold capital; fun_prop
theorem stakeMeas (a s C : ℝ) : Measurable (stake (n:=n) a s C) := by
  unfold stake
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const
theorem weightMeas (p : ℝ) : Measurable (weight (n:=n) p) := by
  unfold weight frac cost;fun_prop
theorem slopeMeas (p : ℝ) : Measurable (slopeW (n:=n) p) := by
  have h : Measurable (fun v : AuditE n => coeff (cost p v)) := by
    unfold coeff cost
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const
  exact (measurable_const.mul h).mul_const _

theorem stakeBounds {C : ℝ} (pos : 0 < C) (a s : ℝ) (v : AuditE n) :
    0 ≤ stake a s C v ∧ stake a s C v ≤ C := by
  unfold stake
  split
  · exact ⟨(exp_pos _).le,‹_›⟩
  · exact ⟨le_rfl,pos.le⟩

theorem clipStep {p a s t : ℝ} (hp : 0 < p) (lt : p < 1)
    (gap : (1-p)*(lam p)^2 ≤ a-p) (advance : p ≤ t-s) (v x : AuditE n) (C : ℝ) :
    capital p t C (v+x) ≤ capital a s C v +
      stake a s C v * weight p v * (exp (‖x‖^2)-exp 1) +
      ⟪(stake a s C v * slopeW p v) • v,x⟫ := by
  rw [real_inner_smul_left]
  unfold capital stake
  split
  · rename_i lo
    rw [min_eq_right lo]
    exact (min_le_right _ _).trans ((oneStep hp lt gap advance v x).trans_eq (by ring))
  · rename_i hi
    rw [min_eq_left (le_of_not_ge hi)]
    simp

variable [IsProbabilityMeasure μ] {h : MeasurableSpace Ω} {C : ℝ}

theorem capitalInt (pos : 0 < C) {V : Ω → AuditE n}
    (hv : StronglyMeasurable[m] V) (a s : ℝ) :
    Integrable (fun ω => capital a s C (V ω)) μ := by
  refine (integrable_const C).mono'
    ((capitalMeas _ _ _).comp hv.measurable).aestronglyMeasurable ?_
  filter_upwards with ω
  unfold capital
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min pos.le (exp_pos _).le)]
  exact min_le_left _ _

theorem weightedExpense {f W : Ω → ℝ} (hh : h ≤ m)
    (hw : StronglyMeasurable[h] W) (bound : ∀ ω, 0 ≤ W ω ∧ W ω ≤ C)
    (int : Integrable f μ) (le : μ[f | h] ≤ᵐ[μ] fun _ => exp 1) :
    Integrable (fun ω => W ω * (f ω-exp 1)) μ ∧
      (∫ ω, W ω * (f ω-exp 1) ∂μ) ≤ 0 := by
  have b : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ C := Eventually.of_forall fun ω =>
    by rw [Real.norm_eq_abs,abs_of_nonneg (bound ω).1];exact (bound ω).2
  have hg : Integrable (W * f) μ := int.bdd_mul (hw.mono hh).aestronglyMeasurable b
  have hc : Integrable (fun ω => W ω * exp 1) μ :=
    (integrable_const (exp 1)).bdd_mul (hw.mono hh).aestronglyMeasurable b
  have pull := condExp_mul_of_stronglyMeasurable_left hw hg int
  have est : (∫ ω, W ω * f ω ∂μ) ≤ ∫ ω, W ω * exp 1 ∂μ := by
    change (∫ ω, (W*f) ω ∂μ) ≤ _
    rw [←integral_condExp hh]
    refine integral_mono_ae integrable_condExp hc ?_
    filter_upwards [pull,le] with ω he lt
    rw [he]
    exact mul_le_mul_of_nonneg_left lt (bound ω).1
  simp_rw [mul_sub]
  have hg' : Integrable (fun ω => W ω*f ω) μ := hg
  exact ⟨hg'.sub hc,by rw [integral_sub hg' hc];exact sub_nonpos.mpr est⟩

theorem decreases {p a s t : ℝ} (hp : 0 < p) (lt : p < 1)
    (gap : (1-p)*(lam p)^2 ≤ a-p) (advance : p ≤ t-s)
    (pos : 0 < C) (hh : h ≤ m) {V X : Ω → AuditE n}
    (adapt : StronglyMeasurable[h] V) (hv : MemLp V 2 μ)
    (hx : MemLp X 2 μ) (hm : StronglyMeasurable[m] X)
    (mean : μ[X|h] =ᵐ[μ] 0) (int : Integrable (fun ω => exp (‖X ω‖^2)) μ)
    (tail : μ[fun ω => exp (‖X ω‖^2) | h] ≤ᵐ[μ] fun _ => exp 1) :
    (∫ ω, capital p t C (V ω + X ω) ∂μ) ≤ ∫ ω, capital a s C (V ω) ∂μ := by
  let W := fun ω => stake a s C (V ω) * weight p (V ω)
  let U := fun ω => (stake a s C (V ω)*slopeW p (V ω)) • V ω
  have ms : StronglyMeasurable[h] (fun ω => stake a s C (V ω)) :=
    ((stakeMeas _ _ _).comp adapt.measurable).stronglyMeasurable
  have mw : StronglyMeasurable[h] W :=
    ms.mul (((weightMeas _).comp adapt.measurable).stronglyMeasurable)
  have mu : StronglyMeasurable[h] U :=
    (ms.mul (((slopeMeas _).comp adapt.measurable).stronglyMeasurable)).smul adapt
  have wb (ω) : 0 ≤ W ω ∧ W ω ≤ C := by
    obtain ⟨h1,h2⟩ := stakeBounds pos a s (V ω)
    obtain ⟨h3,h4,_⟩ := weights hp lt (V ω)
    exact ⟨mul_nonneg h1 h3,(mul_le_of_le_one_right h1 h4).trans h2⟩
  have sq : MemLp U 2 μ := by
    apply hv.of_le_mul (c := C*lam p) (mu.mono hh).aestronglyMeasurable
    filter_upwards with ω
    obtain ⟨h1,h2⟩ := stakeBounds pos a s (V ω)
    obtain ⟨_,_,h3,h4⟩ := weights hp lt (V ω)
    rw [show U ω = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h1 h3)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h4 h3 pos.le) (norm_nonneg _)
  have left : Integrable (fun ω => capital p t C (V ω+X ω)) μ :=
    capitalInt (m:=m) pos ((adapt.mono hh).add hm) _ _
  have right := capitalInt (m:=m) (μ:=μ) pos (adapt.mono hh) a s
  obtain ⟨i,j⟩ := weightedExpense (m:=m) hh mw wb int tail
  have r := @audit_integrable_inner n Ω m μ _ _ sq hx
  have z := audit_conditional_orthogonality (m:=m) hh sq hx mu mean
  refine (integral_mono left ((right.add i).add r)
    (fun ω => clipStep hp lt gap advance _ _ _)).trans ?_
  erw [integral_add (right.add i) r,integral_add right i,z,add_zero]
  exact add_le_of_nonpos_right j

noncomputable def rate (T k : ℕ) := 1 / (2*(T:ℝ)+4*k)
noncomputable def budget (T k : ℕ) := (k:ℝ)/(2*T) - (k:ℝ)^2/(6*(T:ℝ)^2)

theorem stepRates {T k : ℕ} (h : k < T) :
    let p := rate T (k+1)
    0 < p ∧ p < 1 ∧ (1-p)*(lam p)^2 ≤ rate T k-p ∧ p ≤ budget T (k+1)-budget T k := by
  have lt : (k:ℝ)+1 ≤ T := by exact_mod_cast h
  have kn : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have tp : 0 < (T:ℝ) := by linarith
  let a := 2*(T:ℝ)+4*k
  have ap : 0 < a := by unfold a;positivity
  have eq : rate T (k+1) = 1/(a+4) := by unfold rate a;push_cast;ring
  rw [eq]
  dsimp only
  refine ⟨by positivity,(div_lt_one (by positivity : 0 < a+4)).mpr (by linarith),?_,?_⟩
  · change _ ≤ 1/a - 1/(a+4)
    have l : lam (1/(a+4)) = 2/(a+3) := by
      unfold lam
      have ne : 1-1/(a+4) ≠ 0 :=
        (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))).ne'
      rw [div_eq_div_iff ne (by positivity)]
      field_simp
      ring
    rw [l]
    field_simp
    nlinarith
  · unfold budget a
    push_cast
    field_simp
    nlinarith [mul_nonneg kn (sub_nonneg.mpr lt)]

variable {T : ℕ}

noncomputable def walk (x : Fin T → Ω → AuditE n) (k : ℕ) (ω : Ω) :=
  ∑ i ∈ univ.filter (fun i : Fin T => i.val < k), x i ω

theorem walkNext (x : Fin T → Ω → AuditE n) (k : ℕ) (lt : k < T) :
    walk x (k+1) = fun ω => walk x k ω + x ⟨k,lt⟩ ω := by
  have eq : univ.filter (fun i : Fin T => i.val < k+1) =
      insert (⟨k,lt⟩ : Fin T) (univ.filter (fun i : Fin T => i.val < k)) := by
    ext j
    simp [Fin.ext_iff]
    omega
  funext ω
  unfold walk
  rw [eq,sum_insert (by simp),add_comm]

theorem walkEstimate (C : ℝ) (pos : 0 < C) (hist : ℕ → MeasurableSpace Ω)
    (x : Fin T → Ω → AuditE n) (inc : Monotone hist) (sub : ∀ k, hist k ≤ m)
    (sq : ∀ i, MemLp (x i) 2 μ) (meas : ∀ i, StronglyMeasurable[hist (i.val+1)] (x i))
    (zero : ∀ i, μ[x i | hist i.val] =ᵐ[μ] 0)
    (int : ∀ i, Integrable (fun ω => exp (‖x i ω‖^2)) μ)
    (tail : ∀ i, μ[fun ω => exp (‖x i ω‖^2) | hist i.val] ≤ᵐ[μ] fun _ => exp 1)
    (k : ℕ) (le : k ≤ T) :
    StronglyMeasurable[hist k] (walk x k) ∧ MemLp (walk x k) 2 μ ∧
    (∫ ω, capital (rate T k) (budget T k) C (walk x k ω) ∂μ) ≤ 1 := by
  induction k with
  | zero =>
    have e : walk x 0 = 0 := by ext ω; simp [walk]
    rw [e]
    refine ⟨stronglyMeasurable_zero,MemLp.zero,?_⟩
    simp [capital,budget]
  | succ k ih =>
    have lt : k < T := le
    let i : Fin T := ⟨k,lt⟩
    obtain ⟨hv,lv,iv⟩ := ih lt.le
    obtain ⟨hp,lp,gap,b⟩ := stepRates lt
    rw [walkNext x k lt]
    refine ⟨(hv.mono (inc (Nat.le_succ k))).add (meas i),lv.add (sq i),?_⟩
    exact (decreases (m:=m) hp lp gap b pos (sub k) hv lv (sq i)
      ((meas i).mono (sub _)) (zero i) (int i) (tail i)).trans iv

theorem tailBound (hT : 0 < T) (hist : ℕ → MeasurableSpace Ω)
    (x : Fin T → Ω → AuditE n) (inc : Monotone hist) (sub : ∀ k, hist k ≤ m)
    (sq : ∀ i, MemLp (x i) 2 μ) (meas : ∀ i, StronglyMeasurable[hist (i.val+1)] (x i))
    (zero : ∀ i, μ[x i | hist i.val] =ᵐ[μ] 0)
    (int : ∀ i, Integrable (fun ω => exp (‖x i ω‖^2)) μ)
    (tail : ∀ i, μ[fun ω => exp (‖x i ω‖^2) | hist i.val] ≤ᵐ[μ] fun _ => exp 1)
    {t : ℝ} (ht : 0 < t) :
    (μ {ω | 2 * (1+t)^2 * T ≤ ‖∑ k, x k ω‖^2}).toReal ≤ exp (-t^2/3) := by
  let C := exp (t^2/3)
  let F := fun ω => capital (rate T T) (budget T T) C (walk x T ω)
  have pos := exp_pos (t^2/3)
  obtain ⟨hv,_,bd⟩ := walkEstimate C pos hist x inc sub sq meas zero int tail T le_rfl
  have integrable : Integrable F μ := capitalInt (m:=m) pos (hv.mono (sub T)) _ _
  have nn : 0 ≤ᵐ[μ] F := Eventually.of_forall fun ω => le_min pos.le (exp_pos _).le
  have mark : C * μ.real {ω | C ≤ F ω} ≤ 1 :=
    (mul_meas_ge_le_integral_of_nonneg nn integrable C).trans bd
  have contained : {ω | 2 * (1+t)^2 * T ≤ ‖∑ k, x k ω‖^2} ⊆ {ω | C ≤ F ω} := by
    intro ω hω
    have eq : walk x T ω = ∑ i, x i ω := by
      rw [walk,filter_true_of_mem (fun i _ => i.isLt)]
    change 2 * (1+t)^2 * T ≤ ‖∑ k, x k ω‖^2 at hω
    change C ≤ F ω
    unfold F capital C
    apply le_min le_rfl
    apply exp_le_exp.mpr
    have p : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
    rw [eq,show budget T T = 1/3 by unfold budget;field_simp;ring,rate]
    field_simp
    nlinarith [mul_pos p ht]
  refine le_trans (measureReal_mono (μ:=μ) contained) ?_
  rw [neg_div,exp_neg,←one_div]
  exact (le_div_iff₀ pos).mpr (by rwa [mul_comm])

-- Normalize by σ and apply the conditional vector estimate. The paper's
-- corollary follows using the two-phase argument in the frozen module.
theorem hilbertTail : AuditHilbertTail := by
  intro n T hT Ω m μ prob h a σ hσ inc sub sq meas mean int tail t ht
  let x := fun i => σ⁻¹ • a i
  have xint (i) : MemLp (x i) 2 μ := (sq i).const_smul _
  have xm (i) : StronglyMeasurable[h (i.val+1)] (x i) := (meas i).const_smul _
  have mean' (i) : μ[x i | h i.val] =ᵐ[μ] 0 := by
    filter_upwards [condExp_smul (μ:=μ) σ⁻¹ (a i) (h i.val),mean i] with ω eq z
    change μ[σ⁻¹ • a i | h i.val] ω = 0
    rw [eq,Pi.smul_apply,z,Pi.zero_apply,smul_zero]
  have normEq (z : AuditE n) : ‖σ⁻¹ • z‖^2 = ‖z‖^2 / σ^2 := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,div_eq_mul_inv,mul_comm]
  have same (i) : (fun ω => exp (‖x i ω‖^2)) = fun ω => exp (‖a i ω‖^2/σ^2) := by
    ext ω;rw [show x i ω = σ⁻¹ • a i ω from rfl,normEq]
  have h1 := tailBound hT h x inc sub xint xm mean' (fun i => by rw [same];exact int i)
    (fun i => by rw [same];exact tail i) ht
  refine le_trans (measureReal_mono (μ:=μ) ?_) h1
  intro ω hω
  change 2 * (1+t)^2 * T ≤ ‖∑ k, σ⁻¹ • a k ω‖^2
  rw [←smul_sum,normEq,le_div_iff₀ (sq_pos_of_pos hσ)]
  exact hω

theorem prove_claim_1 : Audit.A4055.claim_1 := claim_1_of_hilbertTail hilbertTail

end Sub.S7877
