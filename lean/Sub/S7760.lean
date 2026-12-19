import Mathlib
import Audit.A4336

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7760

open Audit.A4336

open Matrix
open scoped Classical
variable {n : ℕ}

theorem vandermonde_spectrum (A : Matrix (Fin n) (Fin n) ℂ) (w d : Fin n → ℂ)
    (inj : Function.Injective w)
    (e : ∀ i k, (∑ j, A i j * (w k)^j.val) = (w k)^i.val * d k) :
    A.charpoly.roots = Finset.univ.val.map d := by
  have z : (vandermonde w)ᵀ.det ≠ 0 := by
    rw [det_transpose]; exact det_vandermonde_ne_zero_iff.mpr inj
  have h : A * (vandermonde w)ᵀ = (vandermonde w)ᵀ * diagonal d := by
    ext i k
    rw [Matrix.mul_apply,Matrix.mul_diagonal]
    simp only [Matrix.transpose_apply,Matrix.vandermonde_apply]
    exact e i k
  rw [Matrix.charpoly_eq_of_mul_eq_mul z h,Matrix.charpoly_diagonal,Polynomial.roots_prod]
  · simp
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)

noncomputable def unity (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

theorem unity_pow (hn : n ≠ 0) : unity n ^ n = 1 :=
  (Complex.isPrimitiveRoot_exp n hn).pow_eq_one

theorem unity_inj (hn : n ≠ 0) {i j : Fin n} (h : unity n ^ i.val = unity n ^ j.val) : i = j :=
  Fin.ext ((Complex.isPrimitiveRoot_exp n hn).pow_inj i.isLt j.isLt h)

theorem skew_index [NeZero n] (a : Fin n → ℝ) (i k : Fin n) :
    skewCirculant a i (i+k) =
      if n ≤ i.val + k.val then -(a k : ℂ) else (a k : ℂ) := by
  simp only [skewCirculant,Matrix.of_apply]
  by_cases wrap : n ≤ i.val + k.val
  · have e : (i+k).val = i.val+k.val-n := by rw [Fin.val_add_eq_ite,ite_eq_left wrap]
    have b : ¬ i.val ≤ (i+k).val := by omega
    simp only [b,↓reduceDIte,ite_eq_left wrap]
    congr 3
    apply Fin.ext
    simp only
    omega
  have e : (i+k).val = i.val+k.val := by rw [Fin.val_add_eq_ite,ite_eq_right wrap]
  have b : i.val ≤ (i+k).val := by omega
  simp only [b,↓reduceDIte,ite_eq_right wrap]
  congr 2
  apply Fin.ext
  simp only
  omega

theorem skew_linear [NeZero n] (a : Fin n → ℝ) (z : ℂ) (hz : z^n = -1) (i : Fin n) :
    (∑ j, skewCirculant a i j * z^j.val) =
      z^i.val * ∑ k, (a k : ℂ) * z^k.val := by
  rw [← Equiv.sum_comp (Equiv.addLeft i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change skewCirculant a i (i+k) * z^(i+k).val = _
  rw [skew_index,Fin.val_add_eq_ite]
  split
  · next h =>
      have e : z^i.val * z^k.val = z^(i.val+k.val-n) * (-1) := by
        rw [← hz,← pow_add,← pow_add,Nat.sub_add_cancel h]
      rw [mul_left_comm _ (a k : ℂ),e]
      ring
  rw [pow_add]
  ring

-- Theorem 10.2. A wrap contributes a minus sign, hence the nodes satisfy z^n = -1.
theorem prove_claim_29 : Audit.A4336.claim_29 := by
  intro n hn a
  let : NeZero n := ⟨hn.ne'⟩
  let u := Complex.exp (Complex.I * (Real.pi / (n:ℝ) : ℝ))
  let w := fun j : Fin n => u * (unity n)^j.val
  have inj : Function.Injective w := by
    intro i j e
    exact unity_inj hn.ne' (mul_left_cancel₀ (show u ≠ 0 from Complex.exp_ne_zero _) e)
  have root (j : Fin n) : (w j)^n = -1 := by
    have n0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold w u
    rw [mul_pow,pow_right_comm,unity_pow hn.ne',one_pow,mul_one,← Complex.exp_nat_mul,
      Complex.ofReal_div,Complex.ofReal_natCast]
    convert Complex.exp_pi_mul_I using 2
    field_simp
  have coef (j k : Fin n) : Complex.exp (Complex.I * (Real.pi / (n:ℝ) : ℝ) *
      (((2*j.val+1)*k.val : ℕ):ℂ)) = (w j)^k.val := by
    unfold w u unity
    rw [← Complex.exp_nat_mul,← Complex.exp_add,← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  apply vandermonde_spectrum _ w _ inj
  intro i j
  rw [skew_linear a _ (root j)]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← coef]
  push_cast
  rfl

theorem step_pow [NeZero n] (z : ℂ) (hz : z^n = 1) (i : Fin n) :
    z^(i+1).val = z^i.val * z := by
  rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,← pow_succ]
  by_cases bound : i.val+1 < n
  · rw [Nat.mod_eq_of_lt bound]
  rw [show i.val+1 = n by omega,Nat.mod_self,pow_zero,hz]

theorem direct_entry [NeZero n] (hn : 3 ≤ n) (i j : Fin n) :
    hermAdj (directedCycle n) i j =
      (if j = i+1 then Complex.I else 0) - (if j = i-1 then Complex.I else 0) := by
  have ne (i : Fin n) : i ≠ i+1 := by
    intro he
    have e : (0 : Fin n) = 1 := add_left_cancel ((add_zero i).trans he)
    have t := congrArg Fin.val e
    rw [Fin.val_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega)] at t
    omega
  have no : i ≠ (i+1)+1 := by
    intro he
    have e : (0 : Fin n) = 1+1 := add_left_cancel ((add_zero i).trans
      (he.trans (add_assoc _ _ _)))
    have t := congrArg Fin.val e
    rw [Fin.val_zero,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 1+1 < n)] at t
    omega
  have other : j = i-1 ↔ i = j+1 := by rw [eq_sub_iff_add_eq,eq_comm]
  simp only [hermAdj,Matrix.of_apply,directedCycle,show 0 < n by omega,↓reduceDIte,other]
  by_cases e : i = j
  · subst j; simp [ne i]
  by_cases s : j = i+1
  · subst j; simp [ne i,no]
  simp [e,s]
  split <;> simp

theorem direct_eval [NeZero n] (hn : 3 ≤ n) (z : ℂ) (hz : z^n = 1)
    (nz : z ≠ 0) (i : Fin n) :
    (∑ j, hermAdj (directedCycle n) i j * z^j.val) =
      z^i.val * ((z-z⁻¹) * Complex.I) := by
  have e : z^(i-1).val = z^i.val * z⁻¹ := by
    have t := step_pow z hz (i-1)
    rw [sub_add_cancel] at t
    rw [t,mul_assoc,mul_inv_cancel₀ nz,mul_one]
  simp only [direct_entry hn,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,e,step_pow z hz]
  ring

-- Lemma 10.1. The inverse powers of the primitive root give the sign of the sine in the paper.
theorem prove_claim_28 : Audit.A4336.claim_28 := by
  intro n hn
  let : NeZero n := ⟨by omega⟩
  let w := fun k : Fin n => ((unity n)^k.val)⁻¹
  have inj : Function.Injective w := fun _ _ h =>
    unity_inj (by omega) (inv_injective h)
  apply vandermonde_spectrum _ w _ inj
  intro i k
  have p : (w k)^n = 1 := by
    unfold w
    rw [inv_pow,pow_right_comm,unity_pow (by omega),one_pow,inv_one]
  have nz : w k ≠ 0 := inv_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
  rw [direct_eval hn _ p nz]
  congr 1
  rw [Complex.ofReal_sin,Complex.sin]
  let t : ℝ := 2 * Real.pi * k.val / n
  have u : Complex.exp ((t:ℂ) * Complex.I) = unity n ^ k.val := by
    rw [unity,← Complex.exp_nat_mul]
    congr 1
    unfold t
    push_cast
    ring
  change (w k - (w k)⁻¹) * Complex.I = 2 *
    ((Complex.exp (-(t:ℂ)*Complex.I) - Complex.exp ((t:ℂ)*Complex.I)) * Complex.I/2)
  unfold w
  rw [neg_mul,Complex.exp_neg,u,inv_inv]
  ring

end Sub.S7760
