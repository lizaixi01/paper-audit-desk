import Mathlib
import Audit.A2371

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7850

open Audit.A2371

open Polynomial Finset

noncomputable def dCoeff (n k : ℕ) : ℚ := delannoyCoefficient n k
noncomputable def cCoeff (n k : ℕ) : ℚ := dCoeff n k * (Nat.centralBinom k:ℚ)
noncomputable def lev (n : ℕ) : ℚ := (n:ℚ) * (n+1)

theorem dStep {n k : ℕ} (hk : k ≤ n) :
    dCoeff n (k+1) * ((k:ℚ)+1)^2 =
      dCoeff n k * (lev n - (k:ℚ)*(k+1)) := by
  have h : delannoyCoefficient n (k+1) * (k+1)^2 =
      delannoyCoefficient n k * ((n-k)*(n+k+1)) := by
    unfold delannoyCoefficient
    rw [← Nat.add_assoc]
    calc
      _ = (n.choose (k+1)*(k+1))*((n+k+1).choose (k+1)*(k+1)) := by ring
      _ = _ := by rw [Nat.choose_succ_right_eq, ← Nat.add_one_mul_choose_eq]; ring
  have he := congrArg (Nat.cast : ℕ → ℚ) h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_sub hk] at he
  unfold dCoeff lev
  rw [he]
  push_cast
  ring

theorem cStep {n k : ℕ} (hk : k ≤ n) :
    cCoeff n (k+1) * ((k:ℚ)+1)^3 =
      cCoeff n k * (2*(2*(k:ℚ)+1)*(lev n - (k:ℚ)*(k+1))) := by
  have hc : ((k:ℚ)+1)*Nat.centralBinom (k+1) = 2*(2*(k:ℚ)+1)*Nat.centralBinom k := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  unfold cCoeff
  calc
    _ = (dCoeff n (k+1)*((k:ℚ)+1)^2) * (((k:ℚ)+1)*Nat.centralBinom (k+1)) := by ring
    _ = _ := by rw [dStep hk, hc]; ring

noncomputable def zVar : ℚ[X] := (1+X)*X
noncomputable def wVar : ℚ[X] := 2*X+1
noncomputable def dPoly (n : ℕ) := ∑ k ∈ range (n+1), C (dCoeff n k) * X^k
noncomputable def cPoly (n : ℕ) := ∑ k ∈ range (n+1), C (cCoeff n k) * zVar^k

theorem dPolyCoeff (n m : ℕ) : (dPoly n).coeff m = dCoeff n m := by
  rw [dPoly, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq]
  split
  · rfl
  · next h =>
    rw [mem_range] at h
    simp [dCoeff, delannoyCoefficient, Nat.choose_eq_zero_of_lt (show n < m by omega)]

theorem cFormula (n k : ℕ) :
    cCoeff n k = (((n+k).choose (2*k) * ((2*k).choose k)^2 : ℕ):ℚ) := by
  have hh := Nat.choose_mul (n := n+k) (show k ≤ 2*k by omega)
  rw [Nat.add_sub_cancel, show 2*k-k = k by omega] at hh
  unfold cCoeff dCoeff delannoyCoefficient Nat.centralBinom
  rw [sq, ← mul_assoc, hh, mul_comm ((n+k).choose k)]
  push_cast
  rfl

theorem listRangeSum (f : ℕ → ℕ) (n : ℕ) :
    (((List.range n).map f).sum : ℚ) = ∑ i ∈ range n, (f i:ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Nat.cast_add, ih, sum_range_succ]
    simp

theorem cPolyCoeff (n m : ℕ) : (cPoly n).coeff m = (compositionCoefficient n m:ℚ) := by
  rw [compositionCoefficient, listRangeSum, cPoly, finsetSum_coeff]
  refine sum_congr rfl ?_
  intro k _
  rw [coeff_C_mul, zVar, mul_pow, coeff_mul_X_pow', coeff_one_add_X_pow, cFormula]
  split <;> simp

theorem dSquareCoeff (n m : ℕ) :
    (dPoly n * dPoly n).coeff m = (squareCoefficient n m:ℚ) := by
  rw [squareCoefficient, listRangeSum, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (dPoly n).coeff i * (dPoly n).coeff j)]
  apply sum_congr rfl
  intro i _
  rw [dPolyCoeff, dPolyCoeff, dCoeff, dCoeff, Nat.cast_mul]

-- The shifted Legendre equation is (Z D')' = n(n+1)D, with Z = X(1+X).
noncomputable def zOp : ℚ[X] →ₗ[ℚ] ℚ[X] :=
  (LinearMap.mul ℚ ℚ[X] zVar).comp derivative

theorem opDef (P : ℚ[X]) : zOp P = zVar * derivative P := rfl

theorem opMul (P Q : ℚ[X]) : zOp (P*Q) = zOp P*Q + P*zOp Q := by
  rw [opDef, derivative_mul, opDef, opDef]
  ring

theorem opConst (c : ℚ) (P : ℚ[X]) : zOp (C c * P) = C c * zOp P := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, Polynomial.smul_eq_C_mul]

theorem opZ : zOp zVar = zVar*wVar := by
  rw [opDef]
  simp only [zVar, wVar, derivative_mul, map_add, derivative_one, derivative_X]
  ring

theorem opW : zOp wVar = 2*zVar := by
  rw [opDef]
  simp [wVar]
  ring

theorem opCoeff (P : ℚ[X]) (m : ℕ) :
    (zOp P).coeff (m+1) = P.coeff (m+1) * ((m:ℚ)+1) + P.coeff m * m := by
  rw [opDef, zVar, mul_assoc, add_mul, one_mul, coeff_add, coeff_X_mul, coeff_X_mul,
    coeff_derivative]
  cases m with
  | zero => rw [coeff_X_mul_zero, Nat.cast_zero, mul_zero]
  | succ i => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

theorem legendreEquation (n : ℕ) : zOp (zOp (dPoly n)) = C (lev n) * zVar * dPoly n := by
  have hd : derivative (zOp (dPoly n)) = C (lev n)*dPoly n := by
    ext m
    rw [coeff_derivative, opCoeff, coeff_C_mul, dPolyCoeff, dPolyCoeff]
    by_cases hm : m ≤ n
    · linear_combination dStep hm
    · have hl : dCoeff n m = 0 := by
        simp [dCoeff, delannoyCoefficient, Nat.choose_eq_zero_of_lt (by omega : n < m)]
      have hu : dCoeff n (m+1) = 0 := by
        simp [dCoeff, delannoyCoefficient, Nat.choose_eq_zero_of_lt (by omega : n < m+1)]
      rw [hl, hu]
      ring
  rw [opDef, hd]
  ring

noncomputable def residual (n : ℕ) (P : ℚ[X]) :=
  zOp (zOp (zOp P)) - 4*C (lev n)*zVar*zOp P - 2*C (lev n)*zVar*wVar*P

theorem residualSub (n : ℕ) (P Q : ℚ[X]) :
    residual n (P-Q) = residual n P - residual n Q := by
  simp only [residual, map_sub]
  ring

theorem squareResidual (n : ℕ) : residual n (dPoly n * dPoly n) = 0 := by
  have h := legendreEquation n
  have hh : zOp (zOp (zOp (dPoly n))) =
      C (lev n) * (zVar*wVar*dPoly n + zVar*zOp (dPoly n)) := by
    rw [h, mul_assoc, opConst, opMul, opZ]
  have he (P : ℚ[X]) : zOp (zOp (zOp (P*P))) =
      2*zOp (zOp (zOp P))*P + 6*zOp (zOp P)*zOp P := by
    simp only [opMul, map_add]
    ring
  rw [residual, he, hh, h, opMul]
  ring

theorem opPower (k : ℕ) : zOp (zVar^k) = C (k:ℚ) * (wVar*zVar^k) := by
  induction k with
  | zero => simp [opDef]
  | succ i ih =>
    rw [pow_succ, opMul, ih, opZ, Nat.cast_succ, map_add, map_one]
    ring

theorem opWeightedPower (k : ℕ) :
    zOp (wVar*zVar^k) = C (k:ℚ)*zVar^k + (2+4*C (k:ℚ))*zVar^(k+1) := by
  have hw : wVar^2 = 1+4*zVar := by unfold wVar zVar; ring
  rw [opMul, opW, opPower, pow_succ]
  linear_combination C (k:ℚ) * zVar^k * hw

theorem opCube (k : ℕ) :
    zOp (zOp (zOp (zVar^k))) =
      C ((k:ℚ)^3)*(wVar*zVar^k) +
      C (2*k*(2*k+1)*(k+1):ℚ)*(wVar*zVar^(k+1)) := by
  have he : (2:ℚ[X])+4*C (k:ℚ) = C (2+4*(k:ℚ)) := by simp only [map_add, map_mul, map_ofNat]
  rw [opPower, opConst, opWeightedPower, he, opConst, map_add, opConst, opConst,
    opPower, opPower, Nat.cast_succ]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat]
  ring

noncomputable def boundaryTerm (n k : ℕ) := C (cCoeff n k * (k:ℚ)^3) * (wVar * zVar^k)

theorem summandResidual {n k : ℕ} (hk : k ≤ n) :
    residual n (C (cCoeff n k)*zVar^k) = boundaryTerm n k - boundaryTerm n (k+1) := by
  rw [residual, opConst, opConst, opConst, opCube, opPower, boundaryTerm, boundaryTerm,
    Nat.cast_succ, cStep hk, pow_succ]
  simp only [map_add, map_mul, map_sub, map_pow, map_one, map_ofNat]
  ring

theorem compositionResidual (n : ℕ) : residual n (cPoly n) = 0 := by
  have h : residual n (cPoly n) = ∑ k ∈ range (n+1), residual n (C (cCoeff n k)*zVar^k) := by
    simp only [residual, cPoly, map_sum, mul_sum, sum_sub_distrib]
  have hz : cCoeff n (n+1) = 0 := by
    simp [cCoeff, dCoeff, delannoyCoefficient]
  rw [h, sum_congr rfl (fun k hk => summandResidual (Nat.le_of_lt_succ (mem_range.mp hk))),
    sum_range_sub']
  simp [boundaryTerm,hz]

-- If P has no terms below degree m, the degree-m coefficient of zOp P
-- is m times that of P. The other two terms of the equation have a factor X.
theorem opLeading {m : ℕ} {P : ℚ[X]} (h : ∀ i < m, P.coeff i = 0) :
    (zOp P).coeff m = P.coeff m * m := by
  cases m with
  | zero => rw [opDef, zVar, mul_comm (1+X), mul_assoc, coeff_X_mul_zero, Nat.cast_zero, mul_zero]
  | succ i => rw [opCoeff, h i (by omega), zero_mul, add_zero, Nat.cast_succ]

theorem opLow {m : ℕ} {P : ℚ[X]} (h : ∀ i < m, P.coeff i = 0) :
    ∀ i < m, (zOp P).coeff i = 0 := by
  intro i hi
  rw [opLeading (fun j hj => h j (hj.trans hi)), h i hi, zero_mul]

theorem zLow {m : ℕ} {P : ℚ[X]} (h : ∀ i < m, P.coeff i = 0) (A : ℚ[X]) :
    (A*zVar*P).coeff m = 0 := by
  rw [show A*zVar*P = X*((A*(1+X))*P) by unfold zVar; ring]
  cases m with
  | zero => exact coeff_X_mul_zero _
  | succ j =>
    rw [coeff_X_mul, coeff_mul]
    apply sum_eq_zero
    intro p hp
    have hh : p.1 + p.2 = j := by simpa using hp
    rw [h p.2 (by omega), mul_zero]

theorem zeroResidual {n : ℕ} {P : ℚ[X]} (h : residual n P = 0) (hz : P.coeff 0 = 0) :
    P = 0 := by
  ext m
  rw [coeff_zero]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m = 0
    · rwa [hm]
    have he := congrArg (fun Q : ℚ[X] => Q.coeff m) h
    unfold residual at he
    rw [coeff_sub, coeff_sub, zLow (opLow ih), mul_right_comm (2*C (lev n)) zVar wVar,
      zLow ih, opLeading (opLow (opLow ih)), opLeading (opLow ih), opLeading ih,
      coeff_zero, sub_zero, sub_zero] at he
    have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast hm
    simpa [hm'] using he

theorem compositionSquare (n : ℕ) : cPoly n = dPoly n * dPoly n := by
  apply sub_eq_zero.mp
  apply zeroResidual (n := n)
  · rw [residualSub, compositionResidual, squareResidual, sub_zero]
  · rw [coeff_sub, cPolyCoeff, coeff_mul, compositionCoefficient, listRangeSum]
    simp only [Nat.antidiagonal_zero, sum_singleton, dPolyCoeff]
    simp [dCoeff, delannoyCoefficient]

theorem prove_claim_2 : Audit.A2371.claim_2 := by
  intro n m
  apply Nat.cast_injective (R := ℚ)
  rw [← cPolyCoeff, ← dSquareCoeff, compositionSquare]

end Sub.S7850
