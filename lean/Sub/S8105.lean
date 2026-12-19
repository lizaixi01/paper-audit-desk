import Mathlib
import Audit.A7296

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8105

open Audit.A7296 Finset PowerSeries
open scoped Classical PowerSeries
abbrev PS := PowerSeries ℂ
variable {n k : ℕ}

-- Exponential generating function coefficients, normalized by n!.
noncomputable def ec (n : ℕ) (f : PS) := (n.factorial:ℂ)*coeff n f
noncomputable def divided (k : ℕ) (f : PS) := C ((k.factorial:ℂ)⁻¹)*f^k

theorem fact (k : ℕ) : (k.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero k

theorem facId {j : ℕ} (h : j ≤ k) :
    (k.choose j:ℂ)*j.factorial*(k-j).factorial = k.factorial := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

theorem ecSum {ι : Type} (n : ℕ) (S : Finset ι) (f : ι → PS) :
    ec n (∑ i∈S, f i) = ∑ i∈S, ec n (f i) := by
  rw [ec,map_sum,mul_sum]
  rfl

theorem ecC (n : ℕ) (a : ℂ) (f : PS) : ec n (C a*f)=a*ec n f := by
  rw [ec,ec,coeff_C_mul]
  ring

theorem ecScale (n : ℕ) (a : ℂ) (f : PS) : ec n (rescale a f)=a^n*ec n f := by
  rw [ec,ec,coeff_rescale]
  ring

theorem rC (a b : ℂ) : rescale a (C b) = C b := by
  ext n
  rw [coeff_rescale,coeff_C]
  split
  next h => subst n;simp
  next => simp

theorem ecProd (n : ℕ) (f g : PS) :
    ec n (f*g) = ∑ j∈range (n+1), (n.choose j:ℂ)*ec j f*ec (n-j) g := by
  rw [ec,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f*coeff j g),mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [←facId h,ec,ec]
  ring

theorem expZero : smkExp 0=1 := by simp [smkExp]
theorem expAdd (a b : ℂ) : smkExp a*smkExp b=smkExp (a+b) := exp_mul_exp_eq_exp_add _ _
theorem expPow (a : ℂ) (k : ℕ) : smkExp a^k=smkExp (k*a) := by
  induction k with
  | zero => simp [expZero]
  | succ k ih => rw [pow_succ,ih,expAdd,Nat.cast_succ,add_mul,one_mul]

theorem ecExp (n : ℕ) (a : ℂ) : ec n (smkExp a)=a^n := by
  rw [smkExp,ecScale,ec,coeff_exp,map_div₀,map_one,map_natCast]
  have := fact n
  field_simp

theorem binExp (n k : ℕ) (s x y a b : ℂ) :
    ec n (smkExp s*(C x*smkExp a+C y*smkExp b)^k) =
      ∑ j∈range (k+1), (k.choose j:ℂ)*x^j*y^(k-j)*(s+j*a+(k-j:ℂ)*b)^n := by
  rw [add_pow,mul_sum,ecSum]
  refine sum_congr rfl ?_
  intro j hj
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  have form : smkExp s*((C x*smkExp a)^j*(C y*smkExp b)^(k-j)*(k.choose j:PS)) =
      C ((k.choose j:ℂ)*x^j*y^(k-j))*smkExp (s+j*a+(k-j:ℂ)*b) := by
    rw [mul_pow,mul_pow,expPow,expPow,Nat.cast_sub h,←expAdd,←expAdd]
    simp only [map_mul,map_pow,map_natCast]
    ring
  rw [form,ecC,ecExp]

theorem oneBin (n k : ℕ) (s x a : ℂ) :
    ec n (smkExp s*(C x*smkExp a+1)^k) =
      ∑ j∈range (k+1), (k.choose j:ℂ)*x^j*(s+j*a)^n := by
  simpa only [map_one,expZero,one_mul,one_pow,mul_one,mul_zero,add_zero] using
    binExp n k s x 1 a 0

theorem y1 (n k : ℕ) (z : ℂ) :
    smkY1 n k z = (k.factorial:ℂ)⁻¹*
      ∑ j∈range (k+1), (k.choose j:ℂ)*(j:ℂ)^n*z^j := by
  change ec n (C _*_) = _
  rw [ecC]
  have e := oneBin n k 0 z 1
  rw [expZero,one_mul] at e
  rw [e]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem prove_claim_1 : Audit.A7296.claim_1 := by
  exact fun n k _ z => y1 n k z

theorem prove_claim_3 : Audit.A7296.claim_3 := by
  intro n k z a b
  change ec n (C _*_) = _
  rw [ecC,oneBin]
  push_cast
  rfl

noncomputable def base (z : ℂ) := C z*smkExp 1+C z⁻¹*smkExp (-1)

theorem zpowId {z : ℂ} (hz : z≠0) (j k : ℕ) :
    z^(2*(j:ℤ)-(k:ℤ))=z^j*z^j/z^k := by
  rw [two_mul,zpow_sub₀ hz,zpow_add₀ hz,zpow_natCast,zpow_natCast]

theorem twoBin (n k : ℕ) (s z : ℂ) (hz : z≠0) :
    ec n (smkExp s*base z^k) = ∑ j∈range (k+1), (k.choose j:ℂ)*
      (s+2*j-k)^n*z^(2*(j:ℤ)-(k:ℤ)) := by
  rw [base,binExp]
  refine sum_congr rfl ?_
  intro j hj
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  have e : z^j*(z⁻¹)^(k-j)=z^(2*(j:ℤ)-(k:ℤ)) := by
    rw [inv_pow,pow_sub₀ z hz h,zpowId hz]
    field_simp
  rw [show s+j*1+(k-j:ℂ)*(-1)=s+2*j-k by ring,←e]
  ring

theorem ecPlusTwo (n k : ℕ) (f : PS) :
    ec n ((f+2)^k) =
      ∑ j∈range (k+1), (k.choose j:ℂ)*2^(k-j)*ec n (f^j) := by
  rw [add_pow,ecSum]
  refine sum_congr rfl ?_
  intro j _
  rw [←ecC]
  congr 1
  simp only [map_mul,map_natCast,map_pow,map_ofNat]
  ring

theorem prove_claim_2 : Audit.A7296.claim_2 := by
  intro n k z hz
  change ec n (C _*((base z+2)^k))=_
  rw [ecC,ecPlusTwo]
  congr 1
  refine sum_congr rfl ?_
  intro j _
  have e := twoBin n j 0 z hz
  rw [expZero,one_mul] at e
  rw [e]
  simp

theorem dividedAdd (k : ℕ) (f g : PS) :
    divided k (f+g) = ∑ j∈range (k+1), divided j f*divided (k-j) g := by
  rw [divided,add_pow,mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  have w : (k.factorial:ℂ)⁻¹*(k.choose j:ℂ) =
      (j.factorial:ℂ)⁻¹*((k-j).factorial:ℂ)⁻¹ := by
    have h₁ := fact k
    have h₂ := fact j
    have h₃ := fact (k-j)
    field_simp
    rw [←facId h]
  have c := congrArg (C : ℂ →+* PS) w
  rw [map_mul,map_mul,map_natCast] at c
  rw [divided,divided]
  calc
    _ = (C (k.factorial:ℂ)⁻¹*(k.choose j:PS))*f^j*g^(k-j) := by ring
    _ = _ := by rw [c];ring

theorem dilate (c : ℂ) (k : ℕ) (f : PS) :
    rescale c (divided k f) = divided k (rescale c f) := by
  rw [divided,map_mul,rC,map_pow,divided]

theorem rE (c a : ℂ) : rescale c (smkExp a) = smkExp (a*c) :=
  rescale_rescale _ _ _

theorem y3Series (n k : ℕ) (z : ℂ) (a b : ℝ) :
    smkY3 n k z a b = ec n (divided k (C z*smkExp a+smkExp b)) := by
  change ec n (C _*(smkExp _*_)) = _
  rw [divided,show C z*smkExp a+smkExp b =
      smkExp b*(C z*smkExp ((a-b:ℝ):ℂ)+1) by
        rw [mul_add,mul_one,mul_left_comm,expAdd]
        push_cast
        ring_nf,mul_pow,expPow]
  push_cast
  rw [mul_comm (k:ℂ) (b:ℂ)]

theorem prove_claim_4 : Audit.A7296.claim_4 := by
  intro n k z a b
  have split : C z*smkExp a+smkExp b =
      rescale (a:ℂ) (C z*smkExp 1+1)+rescale (b:ℂ) (smkExp 1-1) := by
    rw [map_add,map_mul,rC,rE,one_mul,map_one,map_sub,rE,one_mul,map_one]
    ring
  rw [y3Series,split,dividedAdd,ecSum]
  refine sum_congr rfl ?_
  intro j _
  rw [←dilate,←dilate,ecProd]
  refine sum_congr rfl ?_
  intro m _
  rw [ecScale,ecScale]
  change _*( _*smkY1 m j z)*(_*smkS2 (n-m) (k-j))=_
  ring

theorem prove_claim_5 : Audit.A7296.claim_5 := by
  intro n k z a b
  have eq : smkY3 n k z a b =
      ec n (rescale ((a-b:ℝ):ℂ) (divided k (C z*smkExp 1+1)) * smkExp ((b*k:ℝ):ℂ)) := by
    change ec n (C _*(smkExp _*_))=_
    rw [dilate,map_add,map_mul,rC,rE,one_mul,map_one,divided]
    congr 1
    ring
  rw [eq,ecProd]
  refine sum_congr rfl ?_
  intro j _
  rw [ecScale,ecExp]
  change _*(_*smkY1 j k z)*_=_
  ring

theorem secondEuler (n k : ℕ) (x : ℝ) (z : ℂ) (hz : z≠0) :
    smkEsnegx n k x z = ((2:ℂ)^k)⁻¹*
      ∑ j∈range (k+1), (k.choose j:ℂ)*((x:ℂ)+2*j-k)^n*z^(2*(j:ℤ)-(k:ℤ)) := by
  change ec n (((C (2:ℂ))⁻¹*base z)^k*smkExp x)=_
  rw [C_inv,mul_pow,mul_assoc,←map_pow,ecC,inv_pow,mul_comm (base z^k),twoBin n k _ z hz]

theorem shift (n k : ℕ) (x a b : ℝ) (z : ℂ) (hz : z≠0)
    (diff : a-b=1) (origin : 2*(b*k)=x-k) :
    smkEsnegx n k x z = k.factorial*(2:ℂ)^((n:ℤ)-(k:ℤ))/z^k * smkY3 n k (z^2) a b := by
  rw [secondEuler n k x z hz,prove_claim_3,zpow_sub₀ (by norm_num : (2:ℂ)≠0),
    zpow_natCast,zpow_natCast,←mul_assoc,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  have id : (x:ℂ)+2*j-k=2*((b*(k:ℝ)+(j:ℝ)*(a-b):ℝ):ℂ) := by
    norm_cast
    push_cast
    rw [diff]
    linarith
  rw [id,mul_pow,zpowId hz,sq z,mul_pow]
  have nz := fact k
  field_simp

theorem prove_claim_12 : Audit.A7296.claim_12 := by
  intro n k x z pk pz
  apply shift _ _ _ _ _ _ pz
  · have h : (k:ℝ)≠0 := Nat.cast_ne_zero.mpr pk
    field_simp
    ring
  · have h : (k:ℝ)≠0 := Nat.cast_ne_zero.mpr pk
    field_simp

theorem prove_claim_13 : Audit.A7296.claim_13 := by
  intro n k z hz
  exact shift n k 0 (1/2) (-(1/2)) z hz (by norm_num) (by ring)

theorem ecAdd (n : ℕ) (f g : PS) : ec n (f+g)=ec n f+ec n g := by
  rw [ec,ec,ec,map_add,mul_add]

theorem wConstant {z : ℂ} (hz : z≠0) :
    constantCoeff (smkWbase z)=(z+1)^2/z := by
  have E (a : ℂ) : constantCoeff (smkExp a)=1 := by
    rw [←coeff_zero_eq_constantCoeff_apply,smkExp,coeff_rescale,coeff_exp]
    norm_num
  rw [smkWbase,map_add,map_add,map_mul,map_mul,E,E,constantCoeff_C,constantCoeff_C,
    map_ofNat]
  field_simp
  ring

theorem prove_claim_14 : Audit.A7296.claim_14 := by
  intro z hz hneg
  have nz : constantCoeff (smkWbase z) ≠ 0 := by
    rw [wConstant hz]
    exact div_ne_zero (pow_ne_zero _ (fun h => hneg (eq_neg_of_add_eq_zero_left h))) hz
  constructor
  · rw [smkW,coeff_zero_eq_constantCoeff_apply,constantCoeff_inv,wConstant hz]
    simp
  · intro n hn
    let W := (smkWbase z)⁻¹
    have eq : ec n (W * smkWbase z)=0 := by
      rw [PowerSeries.inv_mul_cancel _ nz,ec,coeff_one,ite_eq_right hn.ne',mul_zero]
    have rep : W*smkWbase z =
        C z*(W*smkExp 1)+C z⁻¹*(W*smkExp (-1))+C 2*W := by
      rw [smkWbase,map_ofNat]
      ring
    rw [rep,ecAdd,ecAdd,ecC,ecC,ecC,ecProd,ecProd] at eq
    simp_rw [ecExp,one_pow,mul_one] at eq
    have form (i : ℕ) : ec i W=smkW i z := rfl
    simp_rw [form] at eq
    rw [add_comm _ (2*_)] at eq
    rw [add_assoc]
    refine Eq.trans ?_ eq
    congr 3
    exact sum_congr rfl fun _ _ => by ring

theorem prove_claim_19 : Audit.A7296.claim_19 := by
  intro n k z _
  change ec n (smkWbase z^k) = _*ec n (C _*(smkWbase z^k))
  rw [ecC,←mul_assoc,mul_inv_cancel₀ (fact _),one_mul]

-- Direct tests of the printed indices and factors.
theorem refute_claim_7 : ¬ Audit.A7296.claim_7 := by
  intro h
  have e := h 1 1 1 1 0 (by norm_num)
  rw [prove_claim_3 1 1] at e
  norm_num [y1,smkArr,C_inv,coeff_C_mul,smkExp,
    coeff_exp,Nat.choose,Nat.factorial,sum_range_succ] at e

theorem refute_claim_10 : ¬ Audit.A7296.claim_10 := by
  intro h
  have e := h 1 1 1 1 0 (by decide)
  rw [prove_claim_3 (1+1) 1,prove_claim_3 1 1,prove_claim_3 1 (1-1)] at e
  norm_num [Nat.choose,Nat.factorial,sum_range_succ] at e

theorem refute_claim_20 : ¬ Audit.A7296.claim_20 := by
  intro h
  have e := h 2 2 1 one_ne_zero
  have left := secondEuler 2 2 0 1 one_ne_zero
  have w (k : ℕ) := prove_claim_19 2 k 1 one_ne_zero
  simp_rw [smkEsneg,left,w,fun k => prove_claim_2 2 k 1 one_ne_zero] at e
  norm_num [Nat.choose,Nat.factorial,sum_range_succ] at e

-- T(n,j) is defined using the coefficient at degree 2*n. For n=k=2
-- the printed even formula gives 8, whereas the actual value is 4.
noncomputable def centered : PS := smkExp 1+smkExp (-1)-2

theorem ecCenter (n : ℕ) :
    ec n centered = 1+(-1:ℂ)^n-(if n=0 then 2 else 0) := by
  have sub (f g : PS) : ec n (f-g)=ec n f-ec n g := by
    rw [ec,ec,ec,map_sub,mul_sub]
  have c : ec n 2 = (if n=0 then 2 else 0) := by
    rw [ec,show (2:PS)=1+1 by ring,map_add,coeff_one]
    by_cases e : n=0 <;> norm_num [e]
  rw [centered,sub,ecAdd,ecExp,ecExp,one_pow,c]

theorem centralTest :
    smkCent 2 0=0 ∧ smkCent 2 1=1 ∧ smkCent 2 2=1 := by
  have form (j : ℕ) : smkCent 2 j = ((2*j).factorial:ℂ)⁻¹*ec 4 (centered^j) :=
    ecC _ _ _
  have empty : ec 4 1=0 := by rw [ec,coeff_one];norm_num
  rw [form,form,form,pow_zero,empty,pow_one,sq centered,ecProd]
  norm_num [ecCenter,Nat.factorial,Nat.choose,sum_range_succ]

theorem refute_claim_8 : ¬ Audit.A7296.claim_8 := by
  intro h
  have e := h.1 2 2 (by decide)
  rw [prove_claim_3 2 2] at e
  obtain ⟨a,b,c⟩ := centralTest
  norm_num [a,b,c,Nat.factorial,Nat.choose,sum_range_succ] at e

-- Corrected companion identities. In the central-factorial expansion
-- the coefficient at 2n uses T(n,j), and the shift is positive two.
theorem evenIdentity (n k : ℕ) :
    smkY3 (2*n) k 1 1 (-1) = (k.factorial:ℂ)⁻¹ *
      ∑ j∈range (k+1), (k.choose j:ℂ)*2^(k-j)*((2*j).factorial:ℂ)*smkCent n j := by
  rw [y3Series]
  norm_num only [Complex.ofReal_one,Complex.ofReal_neg,map_one,one_mul]
  rw [show smkExp 1+smkExp (-1)=centered+2 by unfold centered;ring,
    divided,ecC,ecPlusTwo]
  congr 1
  refine sum_congr rfl ?_
  intro j _
  have e : smkCent n j = ((2*j).factorial:ℂ)⁻¹*ec (2*n) (centered^j) := ecC _ _ _
  rw [e]
  have nz := fact (2*j)
  field_simp

theorem oddIdentity (n k : ℕ) (o : Odd n) : smkY3 n k 1 1 (-1)=0 := by
  let g := divided k (smkExp 1+smkExp (-1))
  have sym : rescale (-1) g=g := by
    unfold g
    rw [dilate,map_add,rE,rE,one_mul,neg_one_mul,neg_neg,add_comm]
  have h := ecScale n (-1) g
  rw [sym,o.neg_one_pow,neg_one_mul] at h
  rw [y3Series]
  norm_num only [Complex.ofReal_one,Complex.ofReal_neg,map_one,one_mul]
  change ec n g=0
  linear_combination h/2

-- W has constant shift +2 in its base. Removing it before expanding
-- contributes the alternating sign (-1)^(k-m).
theorem signedIdentity (n k : ℕ) (z : ℂ) :
    smkEsneg n k z = ∑ m∈range (k+1), (k.choose m:ℂ)*(-1:ℂ)^(k-m)*
      ((2:ℂ)^m)⁻¹*smkWneg n m z := by
  have form : (C (2:ℂ))⁻¹ * base z=C (2:ℂ)⁻¹*smkWbase z+C (-1) := by
    rw [C_inv,smkWbase,←show base z=C z*smkExp 1+C z⁻¹*smkExp (-1) from rfl]
    rw [mul_add,show (2:PS)=C (2:ℂ) by rw [map_ofNat],←map_mul,inv_mul_cancel₀ (by norm_num : (2:ℂ)≠0)]
    simp
  change ec n (((C (2:ℂ))⁻¹ * base z)^k * smkExp (0:ℝ)) = _
  rw [Complex.ofReal_zero,expZero,mul_one,form,add_pow,ecSum]
  refine sum_congr rfl ?_
  intro j _
  have id : (C (2:ℂ)⁻¹*smkWbase z)^j*C (-1)^(k-j)*(k.choose j:PS) =
      C ((k.choose j:ℂ)*(-1:ℂ)^(k-j)*((2:ℂ)^j)⁻¹)*smkWbase z^j := by
    rw [←inv_pow]
    simp only [map_mul,map_pow,map_natCast]
    ring
  rw [id,ecC]
  rfl

theorem ecD (n : ℕ) (f : PS) : ec n (derivative f)=ec (n+1) f := by
  rw [ec,ec,coeff_derivative,Nat.factorial_succ]
  push_cast
  ring

theorem derivativeExp (z : ℂ) : derivative (smkExp z)=C z*smkExp z := by
  ext i
  apply mul_left_cancel₀ (fact i)
  change ec i _=ec i _
  rw [ecD,ecC,ecExp,ecExp,pow_succ,mul_comm]

theorem facStep (k : ℕ) :
    C (((k+1).factorial:ℂ)⁻¹)*((k+1:ℕ):PS)=C ((k.factorial:ℂ)⁻¹) := by
  rw [←map_natCast (C : ℂ →+* PS),←map_mul,Nat.factorial_succ]
  have h : ((k+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [Nat.cast_mul]
  field_simp

theorem derivativeDivided (k : ℕ) (f : PS) :
    derivative (divided (k+1) f) = divided k f * derivative f := by
  rw [divided,Derivation.leibniz,derivative_C,smul_zero,add_zero,smul_eq_mul,
    derivative_pow,Nat.add_sub_cancel,←mul_assoc,←mul_assoc,facStep,divided]

-- Differentiation contributes a factor z exp(a t) to the second term.
theorem recursiveIdentity (n k : ℕ) (z : ℂ) (a b : ℝ) :
    smkY3 (n+1) (k+1) z a b = b*((k+1:ℕ):ℂ)*smkY3 n (k+1) z a b +
      ((a:ℂ)-b)*z*(∑ j∈range (n+1), (n.choose j:ℂ)*smkY3 j k z a b*(a:ℂ)^(n-j)) := by
  let g := C z*smkExp a+smkExp b
  have dg : derivative g = C (b:ℂ)*g + C (((a:ℂ)-b)*z)*smkExp a := by
    unfold g
    rw [map_add,Derivation.leibniz,derivative_C,smul_zero,smul_eq_mul,derivativeExp,derivativeExp,
      map_mul,map_sub]
    ring
  have e : divided k g * g=C ((k+1:ℕ):ℂ)*divided (k+1) g := by
    rw [divided,divided,←facStep,pow_succ,map_natCast]
    ring
  have id : derivative (divided (k+1) g) =
      C ((b:ℂ)*((k+1:ℕ):ℂ))*divided (k+1) g +
      C (((a:ℂ)-b)*z)*(divided k g*smkExp a) := by
    rw [derivativeDivided,dg,map_mul C (b:ℂ),mul_add,mul_left_comm _ (C (b:ℂ)),e]
    ring
  rw [y3Series,←ecD,id,ecAdd,ecC,ecC,ecProd]
  simp_rw [ecExp]
  simp_rw [y3Series]
  rfl

-- Using (1+s)(1-s) with s = z exp((a-b)t/2) fixes both indices
-- of the first factor and the translation in the array polynomial.
theorem productIdentity (n k : ℕ) (z : ℂ) (a b : ℝ) (ne : a≠b) :
    smkY3 n k (-(z^2)) a b = (-1:ℂ)^k*k.factorial*(((a-b)/2:ℝ):ℂ)^n*
      ∑ j∈range (n+1), (n.choose j:ℂ)*smkY1 j k z*
        smkArr (n-j) k (2*b*k/(a-b)) z := by
  let t := (((a-b)/2:ℝ):ℂ)
  let x := 2*b*k/(a-b)
  let J := divided k (C z*smkExp 1+1)
  let L := divided k (C z*smkExp 1-1)*smkExp x
  have arr (i) : ec i L = smkArr i k x z := by
    change ec i (C _*_ * smkExp x) = ec i (C _*(smkExp x*_))
    congr 1
    ring
  have xt : (x:ℂ)*t=((b*(k:ℝ):ℝ):ℂ) := by
    unfold x t
    norm_cast
    field_simp [sub_ne_zero.mpr ne]
  have decomp : C (-(z^2))*smkExp ((a-b:ℝ):ℂ)+1 =
      C (-1)*((C z*smkExp t+1)*(C z*smkExp t-1)) := by
    have eq : smkExp ((a-b:ℝ):ℂ) = smkExp t^2 := by
      rw [expPow]
      unfold t
      congr 1
      push_cast
      ring
    rw [eq,map_neg,map_neg,map_one,map_pow]
    ring
  have fac : C (k.factorial:ℂ)*C ((k.factorial:ℂ)⁻¹)=(1:PS) := by
    rw [←map_mul,mul_inv_cancel₀ (fact _),map_one]
  have rep : C ((k.factorial:ℂ)⁻¹)*(smkExp ((b*(k:ℝ):ℝ):ℂ)*
      (C (-(z^2))*smkExp ((a-b:ℝ):ℂ)+1)^k) =
      C ((-1:ℂ)^k*k.factorial)*rescale t (J*L) := by
    unfold J L
    rw [map_mul (rescale t),map_mul (rescale t),dilate,dilate,map_add,map_sub,
      map_mul (rescale t),rC,rE,rE,one_mul,xt,map_one,map_mul C,map_pow C,
      divided,divided,decomp,mul_pow,mul_pow]
    linear_combination -(C (-1)^k * C ((k.factorial:ℂ)⁻¹) *
      (C z*smkExp t+1)^k*(C z*smkExp t-1)^k*smkExp ((b*(k:ℝ):ℝ):ℂ)) * fac
  change ec n (C _*_) = _
  rw [rep,ecC,ecScale,ecProd,←mul_assoc]
  simp_rw [arr]
  rfl

end Sub.S8105
