import Mathlib
import Audit.A3323

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7684

open Audit.A3323

-- Apply the differential operator (1+x²)d/dx - x via the integrating
-- factor (1+x²)^(-1/2). All remainder signs then follow at finite order.
def slopeAt (f : ℝ → ℝ) (x v : ℝ) : Prop :=
  ∃ d, HasDerivAt f d x ∧ (1+x^2)*d - x*f x = v

theorem slope_sub {f g : ℝ → ℝ} {x u v : ℝ} (a : slopeAt f x u) (b : slopeAt g x v) :
    slopeAt (fun t => f t - g t) x (u-v) := by
  obtain ⟨d,hd,rfl⟩ := a
  obtain ⟨e,he,rfl⟩ := b
  exact ⟨_,hd.sub he,by ring⟩

theorem slope_pow (n : ℕ) (c x : ℝ) :
    slopeAt (fun t => c * t^(n+1)) x
      (c * (((n:ℝ)+1)*x^n+(n:ℝ)*x^(n+2))) := by
  refine ⟨_,((hasDerivAt_id' x).pow (n+1)).const_mul c,?_⟩
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  ring

theorem sqrt_slope (x : ℝ) : HasDerivAt (fun t : ℝ => Real.sqrt (1+t^2))
    (x/Real.sqrt (1+x^2)) x := by
  have e := (((hasDerivAt_id' x).pow 2).const_add 1).sqrt (by simp; positivity)
  convert e using 1
  simp
  ring

theorem from_slope {f v : ℝ → ℝ} (a : ℝ) (df : ∀ x, slopeAt f x (v x))
    (pos : ∀ x, 0 < x → 0 < a*v x) (h0 : f 0 = 0) (x : ℝ) (hx : 0 < x) : 0 < a*f x := by
  let F : ℝ → ℝ := fun t => a*f t / Real.sqrt (1+t^2)
  have der (t : ℝ) : HasDerivAt F (a*v t / (Real.sqrt (1+t^2))^3) t := by
    obtain ⟨d,h,e⟩ := df t
    have rt : 0 < Real.sqrt (1+t^2) := by positivity
    have sq := Real.sq_sqrt (show 0 ≤ 1+t^2 by positivity)
    convert (h.const_mul a).div (sqrt_slope t) rt.ne' using 1
    rw [← e]
    field_simp
    rw [sq]
    ring
  have mono : StrictMonoOn F (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f':=fun t => a*v t / (Real.sqrt (1+t^2))^3)
      (convex_Ici 0) (fun t _ => (der t).continuousAt.continuousWithinAt)
      (fun t _ => (der t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    exact div_pos (pos t ht) (by positivity)
  have yes := mono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx.le) hx
  rw [show F 0=0 by simp [F,h0]] at yes
  simpa using (lt_div_iff₀ (show 0 < Real.sqrt (1+x^2) by positivity)).mp yes

noncomputable def truncA (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range (n+1), (-1:ℝ)^i / (2*i+1)*x^(2*i+1)

theorem truncA_succ (n : ℕ) (x : ℝ) :
    truncA (n+1) x = truncA n x +
      (-1:ℝ)^(n+1)/(2*(n+1:ℝ)+1)*x^(2*(n+1)+1) := by
  rw [truncA,truncA,Finset.sum_range_succ _ (n+1),Nat.cast_add,Nat.cast_one]

theorem truncA_der (n : ℕ) (x : ℝ) :
    HasDerivAt (truncA n) (∑ i ∈ Finset.range (n+1), (-(x^2))^i) x := by
  induction n with
  | zero => simpa [show truncA 0 = fun t => t by ext;simp [truncA]] using hasDerivAt_id' x
  | succ n ih =>
    have e := (((hasDerivAt_id' x).pow (2*(n+1)+1)).const_mul
      ((-1:ℝ)^(n+1)/(2*(n+1:ℝ)+1)))
    rw [show truncA (n+1) = fun t => truncA n t +
        (-1:ℝ)^(n+1)/(2*(n+1:ℝ)+1)*t^(2*(n+1)+1) by ext;exact truncA_succ _ _]
    convert ih.add e using 1
    rw [Finset.sum_range_succ _ (n+1)]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Nat.add_sub_cancel]
    field_simp
    ring

theorem trig_bound (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (-1:ℝ)^(n+1)*(Real.arctan x - truncA n x) := by
  let F := fun t => (-1:ℝ)^(n+1)*(Real.arctan t - truncA n t)
  have der (t : ℝ) : HasDerivAt F ((t^2)^(n+1)/(1+t^2)) t := by
    convert ((Real.hasDerivAt_arctan t).sub (truncA_der n t)).const_mul ((-1:ℝ)^(n+1)) using 1
    have g := geom_sum_mul_neg (-(t^2)) (n+1)
    rw [sub_neg_eq_add, neg_pow] at g
    have p : 0 < 1+t^2 := by positivity
    field_simp
    have s : ((-1:ℝ)^(n+1))^2=1 := by rw [← pow_mul,mul_comm,pow_mul];norm_num
    linear_combination (-1:ℝ)^(n+1) * g - ((t^2)^(n+1))*s
  have mono : StrictMonoOn F (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f':=fun t => (t^2)^(n+1)/(1+t^2))
      (convex_Ici 0) (fun t _ => (der t).continuousAt.continuousWithinAt)
      (fun t _ => (der t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Ici,Set.mem_Ioi] at ht
    positivity
  have h := mono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx.le) hx
  rwa [show F 0=0 by simp [F,truncA]] at h

noncomputable def rootCoeff (m : ℕ) : ℝ := dfactOdd m / ((Nat.factorial (m+1):ℝ)*2^m)

theorem root_rec (m : ℕ) :
    (2*(m:ℝ)+4)*rootCoeff (m+1) = (2*(m:ℝ)+1)*rootCoeff m := by
  unfold rootCoeff
  rw [dfactOdd_succ,Nat.factorial_succ (m+1),pow_succ]
  push_cast
  field_simp
  ring

theorem C3_rewrite (m : ℕ) :
    C3 m = 1/(2*(m:ℝ)+1) - rootCoeff m := rfl

theorem C3_nonneg (m : ℕ) : 0 ≤ C3 m := by
  induction m with
  | zero => norm_num [C3]
  | succ m ih =>
    rw [C3_rewrite] at *
    push_cast
    have pos : 0 < 2*(m:ℝ)+1 := by positivity
    have h : (2*(m:ℝ)+1)*rootCoeff m ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ pos).mp (sub_nonneg.mp ih)
    rw [← root_rec] at h
    refine sub_nonneg.mpr (?_ : rootCoeff _ ≤ _)
    refine le_trans (b := 1/(2*(m:ℝ)+4)) ?_ ?_
    · rw [le_div_iff₀ (by positivity),mul_comm]
      exact h
    · exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem C3_rec (m : ℕ) :
    (2*(m:ℝ)+4)*C3 (m+1) - (2*(m:ℝ)+1)*C3 m = 1 / (2*(m+1:ℝ)+1) := by
  rw [C3_rewrite,C3_rewrite]
  have e := root_rec m
  push_cast
  rw [mul_sub,mul_sub,e]
  field_simp
  ring

theorem truncC_succ (n : ℕ) (x : ℝ) :
    sumC3 (n+1) x = sumC3 n x + (-1:ℝ)^(n+1)*C3 (n+1)*x^(2*(n+1)+1) := by
  rw [sumC3,Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1),sumC3]

noncomputable def remC (n : ℕ) (x : ℝ) :=
  x*Real.arctan x - 2*(Real.sqrt (1+x^2)-1) - x*sumC3 n x

noncomputable def forcingC (n : ℕ) (x : ℝ) :=
  Real.arctan x - truncA n x + (-1:ℝ)^(n+1)*(2*(n:ℝ)+1)*C3 n*x^(2*n+3)

theorem remC_base (x : ℝ) :
    slopeAt (remC 0) x (forcingC 0 x) := by
  have s : remC 0 = fun t => t*Real.arctan t - 2*(Real.sqrt (1+t^2)-1) := by
    ext; simp [remC,sumC3]
  rw [s]
  refine ⟨_,((hasDerivAt_id' x).mul (Real.hasDerivAt_arctan x)).sub
    (((sqrt_slope x).sub_const 1).const_mul 2),?_⟩
  have sp : 0 < Real.sqrt (1+x^2) := by positivity
  have sq := Real.sq_sqrt (show 0 ≤ 1+x^2 by positivity)
  norm_num [forcingC,C3,truncA]
  field_simp
  ring_nf
  nlinarith [congrArg (fun z => z*x) sq]

theorem remC_der (n : ℕ) (x : ℝ) :
    slopeAt (remC n) x (forcingC n x) := by
  induction n with
  | zero => exact remC_base x
  | succ n ih =>
    let c := (-1:ℝ)^(n+1) * C3 (n+1)
    have h : remC (n+1) = fun t => remC n t - c*t^((2*(n+1)+1)+1) := by
      ext t
      unfold remC c
      rw [truncC_succ,pow_succ t (2*(n+1)+1)]
      ring
    have e : forcingC (n+1) x = forcingC n x - c *
        ((((2*(n+1)+1:ℕ):ℝ)+1)*x^(2*(n+1)+1)+((2*(n+1)+1:ℕ):ℝ)*x^(2*(n+1)+1+2)) := by
      unfold forcingC c
      rw [truncA_succ,pow_succ (-1:ℝ) (n+1)]
      push_cast
      linear_combination (-1:ℝ)^(n+1)*x^(2*n+3)*C3_rec n
    rw [h,e]
    exact slope_sub ih (slope_pow _ _ _)

theorem remC_sign (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (-1:ℝ)^(n+1)*remC n x := by
  refine from_slope _ (remC_der n) ?_ (by simp [remC]) x hx
  intro t ht
  rw [forcingC,mul_add]
  have s : ((-1:ℝ)^(n+1))^2 = 1 := by rw [←pow_mul,mul_comm,pow_mul];norm_num
  apply add_pos_of_pos_of_nonneg (trig_bound n ht)
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← pow_two,s]
  have := C3_nonneg n
  positivity

theorem remC_rel (n : ℕ) {x : ℝ} (hx : 0 < x) :
    remC n x = x * (Real.arctan x - 2*x/(1+Real.sqrt (1+x^2)) - sumC3 n x) := by
  have sq := Real.sq_sqrt (show 0 ≤ 1+x^2 by positivity)
  have den : 0 < 1+Real.sqrt (1+x^2) := by positivity
  have e : 2 * (Real.sqrt (1+x^2)-1) = x * (2*x/(1+Real.sqrt (1+x^2))) := by
    rw [← mul_div_assoc,eq_div_iff den.ne']
    linarith
  rw [remC,e];ring

theorem prove_claim_6 : Audit.A3323.claim_6 := by
  intro k x hk hx _
  have l := remC_sign (2*k-1) hx
  have r := remC_sign (2*k) hx
  rw [remC_rel _ hx,Nat.sub_add_cancel (show 1 ≤ 2*k by omega),
    pow_mul,neg_one_sq,one_pow,one_mul] at l
  rw [remC_rel _ hx,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,neg_one_mul] at r
  exact ⟨sub_pos.mp (pos_of_mul_pos_right l hx.le), sub_neg.mp
    (neg_of_mul_neg_right (neg_pos.mp r) hx.le)⟩

theorem root_factorial (j : ℕ) :
    rootCoeff j = (Nat.factorial (2*j) : ℝ) /
      ((2:ℝ)^(2*j) * ((Nat.factorial j : ℝ)*(Nat.factorial (j+1) : ℝ))) := by
  have e := fact_odd_eq j
  rw [dfactOdd_succ, Nat.factorial_succ] at e
  push_cast at e
  have h : (Nat.factorial (2*j) : ℝ) = dfactOdd j * 2^j * (Nat.factorial j:ℝ) := by
    apply mul_left_cancel₀ (show (2*(j:ℝ)+1) ≠ 0 by positivity)
    linarith
  unfold rootCoeff
  rw [h,mul_comm 2 j,pow_mul]
  field_simp

noncomputable def convE (m i : ℕ) : ℝ := rootCoeff (m-i-1)/(2*(i:ℝ)+1)
noncomputable def fullConvE (m : ℕ) := ∑ i ∈ Finset.range m, convE m i

theorem coefE_eq (m : ℕ) : Et2 m = 3/(2*(m:ℝ)+1)-fullConvE m := by
  rw [Et2,fullConvE]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have lt := Finset.mem_range.mp hi
  rw [convE,root_factorial,show 2*m - 2*i - 2 = 2*(m-i-1) by omega,
    show m-i-1+1=m-i by omega]
  field_simp

theorem convE_step (m i : ℕ) (hi : i < m) :
    (2*(m:ℝ)+3)*convE (m+1) i - (2*(m:ℝ))*convE m i =
      rootCoeff (m-i) - rootCoeff (m-i-1) := by
  let j := m-i-1
  have h : m-i=j+1 := by unfold j;omega
  have e : (m:ℝ) = (i:ℝ)+j+1 := by exact_mod_cast (show m=i+j+1 by omega)
  unfold convE
  rw [show m+1-i-1=m-i by omega,h]
  change (2*(m:ℝ)+3)*(rootCoeff (j+1)/(2*(i:ℝ)+1)) -
    2*m*(rootCoeff j/(2*(i:ℝ)+1)) = rootCoeff (j+1)-rootCoeff j
  rw [e]
  field_simp
  linarith [root_rec j]

theorem fullConv_step (m : ℕ) :
    (2*(m:ℝ)+3)*fullConvE (m+1) - (2*(m:ℝ))*fullConvE m =
      rootCoeff m + 2/(2*(m:ℝ)+1) := by
  have last : convE (m+1) m = 1/(2*(m:ℝ)+1) := by
    simp [convE,rootCoeff,dfactOdd]
  have s := Finset.sum_congr (s₁:=Finset.range m) rfl
    (fun i hi => convE_step m i (Finset.mem_range.mp hi))
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_sub_distrib] at s
  have telesc : (∑ i ∈ Finset.range m, rootCoeff (m-i)) =
      (∑ i ∈ Finset.range m, rootCoeff (m-i-1)) + (rootCoeff m - 1) := by
    have a := Finset.sum_range_reflect rootCoeff (m+1)
    have b := Finset.sum_range_reflect rootCoeff m
    have z : rootCoeff 0 = 1 := by simp [rootCoeff,dfactOdd]
    simp only [Nat.add_sub_cancel] at a
    rw [Finset.sum_range_succ,Finset.sum_range_succ] at a
    rw [Nat.sub_self,z] at a
    simp_rw [show ∀ i, m-i-1 = m-1-i from fun i => by omega,b]
    linarith
  rw [telesc] at s
  rw [fullConvE,fullConvE,Finset.sum_range_succ _ m,last]
  have e : (2*(m:ℝ)+3)*(1/(2*(m:ℝ)+1)) = 1+2/(2*(m:ℝ)+1) := by
    field_simp;ring
  linarith

theorem coefE_step (m : ℕ) :
    (2*(m:ℝ)+3)*Et2 (m+1) - (2*(m:ℝ))*Et2 m = C3 m := by
  rw [coefE_eq,coefE_eq,C3_rewrite,Nat.cast_add,Nat.cast_one]
  have e : (2*(m:ℝ)+3)*(3/(2*(m+1:ℝ)+1)) - (2*(m:ℝ))*(3/(2*(m:ℝ)+1)) =
      3/(2*(m:ℝ)+1) := by field_simp;ring
  linear_combination e - fullConv_step m

theorem coefE_nonneg (m : ℕ) : 0 ≤ Et2 m := by
  induction m with
  | zero => norm_num [Et2]
  | succ m ih =>
    have a := mul_nonneg (by positivity : 0 ≤ 2*(m:ℝ)) ih
    exact nonneg_of_mul_nonneg_right (by linarith [coefE_step m,C3_nonneg m] :
      0 ≤ (2*(m:ℝ)+3)*Et2 (m+1)) (by positivity)

noncomputable def remE (m : ℕ) (x : ℝ) :=
  (1+2*Real.sqrt (1+x^2))*Real.arctan x - 3*x - sumE m x

noncomputable def forcingE (m : ℕ) (x : ℝ) :=
  -remC m x + (-1:ℝ)^(m+2)*(2*(m+1:ℝ))*Et2 (m+1)*x^(2*m+4)

theorem remE_base (x : ℝ) :
    slopeAt (remE 1) x (forcingE 0 x) := by
  have h : remE 1 = fun t => (1+2*Real.sqrt (1+t^2))*Real.arctan t - 3*t := by
    ext; simp [remE,sumE]
  rw [h]
  refine ⟨_,((((sqrt_slope x).const_mul 2).const_add 1).mul
    (Real.hasDerivAt_arctan x)).sub ((hasDerivAt_id' x).const_mul 3),?_⟩
  have sp : 0 < Real.sqrt (1+x^2) := by positivity
  have sq := Real.sq_sqrt (show 0 ≤ 1+x^2 by positivity)
  norm_num [forcingE,Et2,remC,sumC3]
  field_simp
  ring_nf
  nlinarith [congrArg (fun z => z * x * Real.arctan x) sq]

theorem remE_der (m : ℕ) (x : ℝ) :
    slopeAt (remE (m+1)) x (forcingE m x) := by
  induction m with
  | zero => exact remE_base x
  | succ m ih =>
    let c := (-1:ℝ)^(m+2)*Et2 (m+2)
    have h : remE (m+1+1) = fun t => remE (m+1) t - c*t^(2*(m+2)+1) := by
      ext t
      unfold remE c sumE
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m+1+1)]
      ring
    have e : forcingE (m+1) x = forcingE m x - c *
        ((((2*(m+2):ℕ):ℝ)+1)*x^(2*(m+2))+((2*(m+2):ℕ):ℝ)*x^(2*(m+2)+2)) := by
      unfold forcingE remC c
      rw [truncC_succ,show m+1+2=m+2+1 by omega]
      have a := coefE_step (m+1)
      push_cast at a ⊢
      simp only [pow_succ (-1:ℝ)] at *
      linear_combination (-1:ℝ)^m*x^(2*m+4)*a
    rw [h,e]
    exact slope_sub ih (slope_pow _ _ _)

theorem remE_sign (m : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (-1:ℝ)^(m+2)*remE (m+1) x := by
  refine from_slope _ (remE_der m) ?_ (by simp [remE,sumE]) x hx
  intro t ht
  rw [forcingE,mul_add]
  have s : ((-1:ℝ)^(m+2))^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];norm_num
  apply add_pos_of_pos_of_nonneg
  · rw [show m+2=m+1+1 from rfl,pow_succ,mul_neg_one,neg_mul_neg]
    exact remC_sign m ht
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← pow_two,s]
  have := coefE_nonneg (m+1)
  positivity

theorem prove_claim_5 : Audit.A3323.claim_5 := by
  intro k x hk hx _
  have l := remE_sign (2*k) hx
  have r := remE_sign (2*k-1) hx
  rw [pow_add,pow_mul,neg_one_sq,one_pow,one_mul,one_mul] at l
  rw [show 2*k-1+2 = 2*k+1 by omega,Nat.sub_add_cancel (show 1 ≤ 2*k by omega),pow_succ,pow_mul,
    neg_one_sq,one_pow,one_mul,neg_one_mul] at r
  have den : 0 < 1+2*Real.sqrt (1+x^2) := by positivity
  rw [div_lt_iff₀ den,lt_div_iff₀ den]
  unfold remE at l r
  constructor <;> linarith

end Sub.S7684
