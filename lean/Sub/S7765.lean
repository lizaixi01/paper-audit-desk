import Mathlib
import Audit.A3984

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7765

open Audit.A3984

open Finset Polynomial

-- The value of a polynomial functional on monomials determines its values
-- on products (1-X)^i X^j through Pascal's recurrence.
noncomputable def momentFunc (a : ℕ → ℂ) : ℂ[X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum (fun n => a n • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))

theorem momentX (a : ℕ → ℂ) (j : ℕ) : momentFunc a (X^j) = a j := by
  rw [momentFunc, lsum_apply, show (X : ℂ[X])^j = monomial j 1 by
    rw [← C_mul_X_pow_eq_monomial, map_one, one_mul], sum_monomial_index]
  · simp
  · simp

theorem momentTable (T : ℕ → ℕ → ℂ)
    (ht : ∀ i j, T (i+1) j + T i (j+1) = T i j) (i j : ℕ) :
    momentFunc (T 0) ((1-X)^i * X^j) = T i j := by
  induction i generalizing j with
  | zero => rw [pow_zero, one_mul, momentX]
  | succ i ih =>
    rw [show ((1-X)^(i+1)*X^j : ℂ[X]) = (1-X)^i * X^j - (1-X)^i * X^(j+1) by ring,
      map_sub, ih, ih, sub_eq_iff_eq_add, ht]

theorem momentIdentity {I J : Finset ℕ} {f g : ℕ → ℂ} {p q : ℕ → ℕ}
    (h : kpolyId I J f g p q) (T : ℕ → ℕ → ℂ)
    (ht : ∀ i j, T (i+1) j + T i (j+1) = T i j) :
    ∑ k ∈ I, f k * T (p k) 0 = ∑ k ∈ J, (-1)^q k * g k * T 0 (q k) := by
  have he : (∑ k ∈ I, f k • (1 - X : ℂ[X])^(p k)) =
      ∑ k ∈ J, (((-1:ℂ)^q k) * g k) • (X : ℂ[X])^(q k) := by
    apply Polynomial.funext
    intro x
    simp only [eval_finsetSum, Polynomial.smul_eq_C_mul, eval_mul, eval_C, eval_pow, eval_sub,
      eval_one, eval_X]
    have hx := h (-x)
    rw [← sub_eq_add_neg] at hx
    rw [hx]
    apply sum_congr rfl
    intro k _
    rw [neg_eq_neg_one_mul x, mul_pow]
    ring
  have he' := congrArg (momentFunc (T 0)) he
  have hm (i : ℕ) : momentFunc (T 0) ((1-X)^i) = T i 0 := by
    simpa using momentTable T ht i 0
  simpa only [map_sum, map_smul, hm, momentX, smul_eq_mul] using he'

noncomputable def betaCell (x y : ℂ) :=
  Complex.Gamma x * Complex.Gamma y / Complex.Gamma (x + y)

theorem betaStep {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    betaCell (x+1) y + betaCell x (y+1) = betaCell x y := by
  have hne {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hs : 0 < (x+y).re := by rw [Complex.add_re]; exact add_pos hx hy
  unfold betaCell
  rw [show x + 1 + y = x + y + 1 by ring, ← add_assoc, Complex.Gamma_add_one x (hne hx),
    Complex.Gamma_add_one y (hne hy), Complex.Gamma_add_one (x+y) (hne hs)]
  have hn := hne hs
  have hg := Complex.Gamma_ne_zero_of_re_pos hs
  field_simp

theorem gammaPositiveArgument {u : ℂ} (hu : -1 < u.re) (k : ℕ) :
    0 < ((k:ℂ)+u+1).re := by
  simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem invBinBeta {u : ℂ} (hu : -1 < u.re) (v : ℂ) (k : ℕ) :
    (ksB ((k:ℂ)+u+v+1) (u+1))⁻¹ = (u+1) * betaCell ((k:ℂ)+v+1) (u+1) := by
  have hu' : u + 1 ≠ 0 := by
    intro h
    have h0 := gammaPositiveArgument hu 0
    simp [h] at h0
  rw [ksB, inv_div, Complex.Gamma_add_one (u+1) hu',
    show (k:ℂ)+u+v+1-(u+1)+1 = (k:ℂ)+v+1 by ring, betaCell,
    show (k:ℂ)+v+1+(u+1) = (k:ℂ)+u+v+1+1 by ring]
  ring

theorem betaTransfer {I J : Finset ℕ} {f g : ℕ → ℂ} {p q : ℕ → ℕ}
    (h : kpolyId I J f g p q) {u v : ℂ} (hu : -1 < u.re) (hv : -1 < v.re) :
    (∑ k ∈ I, f k / ksB ((p k:ℂ)+u+v+1) (u+1)) =
    (u+1)/(v+1) * ∑ k ∈ J, (-1)^q k * g k / ksB ((q k:ℂ)+u+v+1) (v+1) := by
  let T (i j : ℕ) := betaCell ((i:ℂ)+v+1) ((j:ℂ)+u+1)
  have ht (i j : ℕ) : T (i+1) j + T i (j+1) = T i j := by
    unfold T
    push_cast
    rw [show (i:ℂ)+1+v+1 = ((i:ℂ)+v+1)+1 by ring,
      show (j:ℂ)+1+u+1 = ((j:ℂ)+u+1)+1 by ring]
    exact betaStep (gammaPositiveArgument hv i) (gammaPositiveArgument hu j)
  have hn : v + 1 ≠ 0 := by
    intro he
    have h0 := gammaPositiveArgument hv 0
    simp [he] at h0
  calc
    _ = (u+1) * ∑ k ∈ I, f k * T (p k) 0 := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro k _
      rw [div_eq_mul_inv, invBinBeta hu v]
      simp only [T, Nat.cast_zero, zero_add]
      ring
    _ = _ := by
      rw [momentIdentity h T ht, mul_sum, mul_sum]
      refine sum_congr rfl ?_
      intro k _
      rw [show (q k:ℂ)+u+v+1 = (q k:ℂ)+v+u+1 by ring, div_eq_mul_inv _ (ksB _ _),
        invBinBeta hv u]
      have hb : betaCell ((q k:ℂ)+u+1) (v+1) = T 0 (q k) := by
        simp only [T, Nat.cast_zero, zero_add, betaCell]
        rw [mul_comm, add_comm ((q k:ℂ)+u+1)]
      rw [hb]
      field_simp

theorem prove_claim_12 : Audit.A3984.claim_12 := by
  intro s n m r f g p q h u v hu hv
  exact betaTransfer h hu hv

noncomputable def shiftedCoef (n : ℕ) (x : ℂ) (k : ℕ) :=
  (-1:ℂ)^(n-k) * ksN n k * (1-x)^(n-k)

noncomputable def plainCoef (n : ℕ) (x : ℂ) (k : ℕ) := ksN n k * x^(n-k)

theorem shiftPower (n : ℕ) (x : ℂ) :
    kpolyId (range (n+1)) (range (n+1)) (shiftedCoef n x) (plainCoef n x) id id := by
  intro t
  calc
    _ = ((1+t) + (-1)*(1-x))^n := by
      rw [add_pow]
      refine sum_congr rfl ?_
      intro k _
      simp only [id, shiftedCoef, ksN, mul_pow]
      ring
    _ = (t + x)^n := by ring
    _ = _ := by
      rw [add_pow]
      refine sum_congr rfl ?_
      intro k _
      simp only [id, plainCoef, ksN]
      ring

theorem betaShift (n : ℕ) (x u v : ℂ) (hu : -1 < u.re) (hv : -1 < v.re) :
    kxL n x (fun k => (ksB ((k:ℂ)+u+v+1) (u+1))⁻¹) =
    (u+1)/(v+1) * kxR n x (fun k => (ksB ((k:ℂ)+u+v+1) (v+1))⁻¹) := by
  have h := betaTransfer (shiftPower n x) hu hv
  unfold kxL kxR
  apply Eq.trans _ (Eq.trans h _)
  · refine sum_congr rfl ?_
    intro k _
    simp only [shiftedCoef, id, div_eq_mul_inv]
    ring
  · apply congrArg (fun z : ℂ => (u+1)/(v+1)*z)
    refine sum_congr rfl ?_
    intro k _
    simp only [plainCoef, id, div_eq_mul_inv]
    ring

theorem binOne (k : ℕ) : ksB ((k:ℂ)+1) 1 = (k:ℂ)+1 := by
  have hk : 0 < ((k:ℂ)+1).re := by simp; positivity
  have hn : (k:ℂ)+1 ≠ 0 := by
    intro h
    simp [h] at hk
  rw [ksB, add_sub_cancel_right, Complex.Gamma_add_one _ hn,
    Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one]
  have hg := Complex.Gamma_ne_zero_of_re_pos hk
  field_simp

theorem prove_claim_18 : Audit.A3984.claim_18 := by
  intro n x
  refine ⟨betaShift n x, ?_⟩
  have h := betaShift n x 0 0 (by norm_num) (by norm_num)
  simpa [binOne, one_div] using h

theorem prove_claim_25 : Audit.A3984.claim_25 := by
  intro u v n hu hv
  let f (k : ℕ) := (-1:ℂ)^k * ksN n k
  let g (_ : ℕ) := (-1:ℂ)^n
  have h : kpolyId (range (n+1)) {n} f g id id := by
    intro t
    rw [sum_singleton]
    calc
      _ = ((-1)*(1+t)+1)^n := by
        rw [add_pow]
        refine sum_congr rfl ?_
        intro k _
        simp only [f, id, ksN, one_pow, mul_pow]
        ring
      _ = _ := by
        rw [show (-1:ℂ)*(1+t)+1 = -1*t by ring, mul_pow]
        rfl
  have he := betaTransfer h hu hv
  rw [sum_singleton] at he
  simp only [id, g, f, ← mul_pow, neg_mul_neg, one_mul, one_pow] at he
  simpa only [div_eq_mul_inv, one_mul] using he

noncomputable def gammaRatio (u v : ℂ) :=
  Complex.Gamma (u+1) * Complex.Gamma (v+1) /
    (Complex.Gamma (u/2+1) * Complex.Gamma (v/2+1) * Complex.Gamma ((u+v)/2+1))

theorem grSymm (u v : ℂ) : gammaRatio u v = gammaRatio v u := by
  unfold gammaRatio
  rw [add_comm u v, mul_comm (Complex.Gamma (u+1)), mul_comm (Complex.Gamma (u/2+1))]

theorem grHalf {x : ℂ} (hx : -1 < x.re) : 0 < (x/2+1).re := by
  simp
  linarith

theorem grValue {u v : ℂ} (hu : -1 < u.re) (hv : -1 < v.re) :
    kpolyH v * kpolyH u / ksB ((u+v)/2) (v/2) = gammaRatio u v := by
  have hun := Complex.Gamma_ne_zero_of_re_pos (grHalf hu)
  have hvn := Complex.Gamma_ne_zero_of_re_pos (grHalf hv)
  unfold kpolyH ksB gammaRatio
  rw [show v - v/2 + 1 = v/2 + 1 by ring, show u - u/2 + 1 = u/2 + 1 by ring,
    show (u+v)/2 - v/2 + 1 = u/2 + 1 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

theorem grRec {u v : ℂ} (hu : -1 < u.re) (hv : -1 < v.re) :
    gammaRatio (u+2) v = 4*(u+1)/(u+v+2) * gammaRatio u v := by
  have nz {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
    rintro rfl
    simp at hz
  have h1 : u + 1 ≠ 0 := nz (by simp; linarith)
  have h2 : u + 1 + 1 ≠ 0 := nz (by simp; linarith)
  have h3 : u / 2 + 1 ≠ 0 := nz (grHalf hu)
  have h4 : (u+v)/2 + 1 ≠ 0 := nz (by simp; linarith)
  have h5 : u + v + 2 ≠ 0 := nz (by simp; linarith)
  unfold gammaRatio
  rw [show u + 2 + 1 = u + 1 + 1 + 1 by ring, show (u+2)/2 + 1 = u/2+1+1 by ring,
    show (u+2+v)/2+1 = (u+v)/2+1+1 by ring,
    Complex.Gamma_add_one _ h2, Complex.Gamma_add_one _ h1,
    Complex.Gamma_add_one _ h3, Complex.Gamma_add_one _ h4]
  have g1 := Complex.Gamma_ne_zero_of_re_pos (grHalf hu)
  have g2 := Complex.Gamma_ne_zero_of_re_pos (grHalf hv)
  have g3 : Complex.Gamma ((u+v)/2 + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h6 : u + 2 ≠ 0 := nz (by simp; linarith)
  field_simp
  ring

theorem grStep {u v : ℂ} (hu : -1 < u.re) (hv : -1 < v.re) :
    gammaRatio (u+2) v + gammaRatio u (v+2) = 4 * gammaRatio u v := by
  have hn : u + v + 2 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  rw [grRec hu hv, grSymm u (v+2), grRec hv hu, grSymm v u, add_comm v u]
  field_simp
  ring

noncomputable def grTable (u v : ℂ) (i j : ℕ) :=
  gammaRatio (2*(i:ℂ)+u) (2*(j:ℂ)+v) / (2^(2*i) * 2^(2*j))

noncomputable def grWeight (u v : ℂ) (i : ℕ) :=
  kpolyH v * kpolyH (2*(i:ℂ)+u) / (2^(2*i) * ksB ((2*(i:ℂ)+u+v)/2) (v/2))

theorem grArgument {u : ℂ} (hu : -1 < u.re) (n : ℕ) : -1 < (2*(n:ℂ)+u).re := by
  simp
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem grPascal {u v : ℂ} (hu : -1 < u.re) (hv : -1 < v.re) (i j : ℕ) :
    grTable u v (i+1) j + grTable u v i (j+1) = grTable u v i j := by
  have hs := grStep (grArgument hu i) (grArgument hv j)
  unfold grTable
  simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one,
    show 2*(i:ℂ)+2+u = 2*(i:ℂ)+u+2 by ring,
    show 2*(j:ℂ)+2+v = 2*(j:ℂ)+v+2 by ring, pow_add]
  field_simp
  linear_combination hs

theorem grFront {u v : ℂ} (hu : -1 < u.re) (hv : -1 < v.re) (i : ℕ) :
    grTable u v i 0 = grWeight u v i := by
  simp only [grTable, grWeight, Nat.cast_zero, mul_zero, zero_add, pow_zero, mul_one,
    ← grValue (grArgument hu i) hv]
  ring

theorem grBack {u v : ℂ} (hu : -1 < u.re) (hv : -1 < v.re) (j : ℕ) :
    grTable u v 0 j = grWeight v u j := by
  rw [← grFront hv hu]
  unfold grTable
  rw [grSymm, mul_comm (2 ^ (2 * 0) : ℂ)]

theorem grTransfer {I J : Finset ℕ} {f g : ℕ → ℂ} {p q : ℕ → ℕ}
    (h : kpolyId I J f g p q) {u v : ℂ} (hu : -1 < u.re) (hv : -1 < v.re) :
    ∑ k ∈ I, f k * grWeight u v (p k) =
      ∑ k ∈ J, (-1)^q k * g k * grWeight v u (q k) := by
  have he := momentIdentity h (grTable u v) (grPascal hu hv)
  simpa only [grFront hu hv, grBack hu hv] using he

theorem prove_claim_15 : Audit.A3984.claim_15 := by
  intro s n m r f g p q h u v hu hv
  exact grTransfer h hu hv

noncomputable def grCoef (u v : ℂ) (k : ℕ) :=
  kxP (2*k) * ksB (2*(k:ℂ)+u) ((2*(k:ℂ)+u)/2) / ksB ((2*(k:ℂ)+u+v)/2) (v/2)

theorem grShift (n : ℕ) (x u v : ℂ) (hu : -1 < u.re) (hv : -1 < v.re) :
    kpolyH v * kxL n x (grCoef u v) = kpolyH u * kxR n x (grCoef v u) := by
  have h := grTransfer (shiftPower n x) hu hv
  have hw (a b : ℂ) (k : ℕ) : grWeight a b k = kpolyH b * grCoef a b k := by
    rw [grWeight, grCoef, kxP, zpow_neg, zpow_natCast, kpolyH, kpolyH]
    ring
  rw [kxL, kxR, mul_sum, mul_sum]
  apply Eq.trans _ (Eq.trans h _)
  · refine sum_congr rfl ?_
    intro k _
    simp only [id, shiftedCoef, hw]
    ring
  · refine sum_congr rfl ?_
    intro k _
    simp only [id, plainCoef, hw]
    ring

theorem prove_claim_21 : Audit.A3984.claim_21 := by
  intro n x u v hu hv
  have h := grShift n x u v hu hv
  unfold grCoef kpolyH at h
  simp_rw [show ∀ k : ℕ, 2*(k:ℂ)+v+u = 2*(k:ℂ)+u+v by intro k; ring] at h
  exact h

theorem binNat {a b : ℕ} (h : b ≤ a) : ksB a b = ksN a b := by
  rw [ksB, ksN, Nat.cast_choose ℂ h, ← Nat.cast_sub h,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial]

theorem centralNat (k : ℕ) : ksB (2*(k:ℂ)) (2*(k:ℂ)/2) = ksN (2*k) k := by
  rw [show 2 * (k:ℂ)/2 = k by ring, show 2*(k:ℂ) = ((2*k : ℕ):ℂ) by push_cast; rfl]
  exact binNat (by omega)

theorem grCoefZero (k : ℕ) : grCoef 0 0 k = kxP (2*k) * ksN (2*k) k := by
  rw [grCoef, add_zero, add_zero, centralNat, zero_div, show 2*(k:ℂ)/2 = k by ring]
  have hb : ksB (k:ℂ) 0 = 1 := by
    have h := binNat (a := k) (b := 0) (Nat.zero_le _)
    simpa only [Nat.cast_zero, ksN, Nat.choose_zero_right, Nat.cast_one] using h
  rw [hb, div_one]

theorem grCoefTwo (k : ℕ) : grCoef 2 2 k = kxP (2*k) * ksC (k+1) := by
  have h := centralNat (k+1)
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one] at h
  rw [grCoef, h, show 2/(2:ℂ) = 1 by norm_num,
    show (2*(k:ℂ)+2+2)/2 = ((k+2 : ℕ):ℂ) by push_cast; ring]
  have hb := binNat (a := k+2) (b := 1) (by omega)
  rw [Nat.cast_one, ksN, Nat.choose_one_right] at hb
  rw [hb, ksC, ksN]
  push_cast
  ring

theorem prove_claim_22 : Audit.A3984.claim_22 := by
  intro n x
  constructor
  · have h0 : kpolyH 0 ≠ 0 := by norm_num [kpolyH, ksB, Complex.Gamma_one]
    have h := mul_left_cancel₀ h0 (grShift n x 0 0 (by norm_num) (by norm_num))
    rw [show grCoef 0 0 = _ from funext grCoefZero] at h
    exact h
  · have h2 : kpolyH 2 ≠ 0 := by
      have h := centralNat 1
      norm_num [ksN] at h
      unfold kpolyH
      norm_num [h]
    have h := mul_left_cancel₀ h2 (grShift n x 2 2 (by norm_num) (by norm_num))
    rw [show grCoef 2 2 = _ from funext grCoefTwo] at h
    exact h

-- A symmetric sequence of moments b(0), 0, b(1), 0, ... and the moments a
-- after translation by 1.
def momentPair (v : ℂ) (a b : ℕ → ℂ) : Prop :=
  (∀ k : ℕ, (k:ℂ)+v+1 ≠ 0) ∧ a 0 = 1 ∧ b 0 = 1 ∧
  (∀ k : ℕ, (k+v+1) * a (k+1) = (2*k+v+1) * a k) ∧
  (∀ k : ℕ, (2*k+v+2) * b (k+1) = (2*k+1 : ℂ) * b k)

noncomputable def evenMom (b : ℕ → ℂ) (n : ℕ) : ℂ := if 2 ∣ n then b (n/2) else 0

theorem momentC (a : ℕ → ℂ) (c : ℂ) (p : ℂ[X]) :
    momentFunc a (C c * p) = c * momentFunc a p := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

theorem diffMoment {v : ℂ} {a b : ℕ → ℂ} (h : momentPair v a b) (p : ℂ[X]) :
    momentFunc (evenMom b) ((1-X^2)*derivative p) =
      (v+1)*momentFunc (evenMom b) (X*p) := by
  have hr (n : ℕ) : ((n:ℂ)+v+2)*evenMom b (n+2) = (n+1:ℂ)*evenMom b n := by
    by_cases he : 2 ∣ n
    · obtain ⟨k,rfl⟩ := he
      rw [show 2*k+2 = 2*(k+1) by omega, evenMom, evenMom,
        ite_eq_left (dvd_mul_right _ _), ite_eq_left (dvd_mul_right _ _),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      push_cast
      exact h.2.2.2.2 k
    · rw [evenMom, evenMom, ite_eq_right (show ¬2 ∣ n+2 by omega), ite_eq_right he, mul_zero, mul_zero]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, ← mul_add, ← map_add, ← mul_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul, mul_left_comm, momentC,
      mul_left_comm X, momentC]
    cases n with
    | zero =>
      rw [pow_zero, derivative_one, mul_zero, map_zero, mul_one,
        show momentFunc (evenMom b) X = 0 by simpa [evenMom] using momentX (evenMom b) 1]
      ring
    | succ n =>
      rw [derivative_X_pow_succ, mul_left_comm, momentC, sub_mul, one_mul, ← pow_add,
        show 2+n = n+2 by omega, map_sub, momentX, momentX, ← pow_succ', momentX]
      linear_combination -c * hr n

theorem translateMoment {v : ℂ} {a b : ℕ → ℂ} (h : momentPair v a b) (n : ℕ) :
    momentFunc (evenMom b) ((1+X)^n) = a n := by
  induction n with
  | zero =>
    simpa [evenMom, h.2.1, h.2.2.1] using momentX (evenMom b) 0
  | succ n ih =>
    have hd : (1-X^2)*derivative ((1+X:ℂ[X])^n) =
        C (n:ℂ) * ((1+X)^n - X*(1+X)^n) := by
      cases n with
      | zero => simp
      | succ n =>
        rw [derivative_pow_succ, map_add derivative, derivative_one, derivative_X, Nat.cast_succ]
        ring
    have hx := diffMoment h ((1+X)^n)
    rw [hd, momentC, map_sub, ih] at hx
    rw [pow_succ', add_mul, one_mul, map_add, ih]
    apply mul_left_cancel₀ (h.1 n)
    linear_combination -(h.2.2.2.1 n) - hx

theorem expandMoment (b : ℕ → ℂ) (p : ℂ[X]) (r x : ℂ) (n : ℕ) :
    momentFunc b ((C r*p + C x)^n) =
      ∑ k ∈ range (n+1), ksN n k * momentFunc b (p^k) * r^k * x^(n-k) := by
  rw [add_pow, map_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast,
    show (C (r^k)*p^k*C (x^(n-k))*C (n.choose k : ℂ)) =
      C (r^k*x^(n-k)*(n.choose k : ℂ))*p^k by rw [map_mul, map_mul]; ring,
    momentC, ksN]
  ring

theorem pickEven (n : ℕ) (b f : ℕ → ℂ) :
    ∑ k ∈ range (n+1), f k * evenMom b k =
      ∑ k ∈ range (n/2+1), f (2*k) * b k := by
  simp only [evenMom, mul_ite, mul_zero, ← sum_filter]
  symm
  apply sum_bij (fun k _ => 2*k)
  · simp only [mem_range, mem_filter]
    omega
  · intro i _ j _ h
    omega
  · simp only [mem_filter, mem_range]
    intro i hi
    exact ⟨i/2, by omega, by omega⟩
  · intro i _
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem momentExpand {v : ℂ} {a b : ℕ → ℂ} (h : momentPair v a b) (n : ℕ) (r x : ℂ) :
    ∑ k ∈ range (n+1), ksN n k * a k * r^k * (x-r)^(n-k) =
    ∑ k ∈ range (n/2+1), ksN n (2*k) * b k * r^(2*k) * x^(n-2*k) := by
  have e : C r * (1+X : ℂ[X]) + C (x-r) = C r * X + C x := by rw [map_sub]; ring
  have he := congrArg (fun p : ℂ[X] => momentFunc (evenMom b) (p^n)) e
  simp only [expandMoment, translateMoment h, momentX] at he
  rw [he]
  let f (k : ℕ) := ksN n k * r^k * x^(n-k)
  apply Eq.trans _ (Eq.trans (pickEven n b f) _)
  · exact sum_congr rfl fun k _ => by unfold f; ring
  · exact sum_congr rfl fun k _ => by unfold f; ring

theorem momentShift {v : ℂ} {a b : ℕ → ℂ} (h : momentPair v a b) (n : ℕ) (x : ℂ) :
    kxL n x a = kxE n x b := by
  have e := momentExpand h n 1 x
  simp only [one_pow, mul_one] at e
  rw [kxE, ← e, kxL]
  apply sum_congr rfl
  intro k _
  rw [show x - 1 = -1 * (1-x) by ring, mul_pow]
  ring

theorem momentInvert {v : ℂ} {a b : ℕ → ℂ} (h : momentPair v a b) (n : ℕ) :
    ∑ k ∈ range (n+1), (-1:ℂ)^k * ksN n k * a k = evenMom b n := by
  have he := expandMoment (evenMom b) (1+X) (-1) 1 n
  rw [map_neg, map_one, show -(1:ℂ[X]) * (1+X) + 1 = C (-1) * X by simp,
    mul_pow, ← map_pow, momentC, momentX] at he
  simp only [translateMoment h, one_pow, mul_one] at he
  have hsign : (-1:ℂ)^n * evenMom b n = evenMom b n := by
    unfold evenMom
    split
    · next he => rw [(even_iff_two_dvd.mpr he).neg_pow, one_pow, one_mul]
    · rw [mul_zero]
  rw [hsign] at he
  rw [he]
  exact sum_congr rfl fun _ _ => by ring

theorem cShift (k : ℕ) : ksN (2*(k+1)) (k+1) =
    2*(2*(k:ℂ)+1)*ksN (2*k) k / (k+1:ℂ) := by
  have h : ((k:ℂ)+1)*Nat.centralBinom (k+1) = 2*(2*(k:ℂ)+1)*Nat.centralBinom k := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero k : (k:ℂ)+1 ≠ 0)).mpr
  rw [mul_comm]
  exact h

theorem cnz (k n : ℕ) [NeZero n] : (k:ℂ) + n ≠ 0 := by
  exact_mod_cast (Nat.add_pos_right k (NeZero.pos n)).ne'

noncomputable def left0 (k : ℕ) := ksN (2*k) k / 2^k
noncomputable def right0 (k : ℕ) := ksN (2*k) k / 2^(2*k)
noncomputable def left1 (k : ℕ) := (2:ℂ)^k / (k+1:ℂ)
noncomputable def right1 (k : ℕ) := 1 / (2*(k:ℂ)+1)
noncomputable def left2 (k : ℕ) := ksN (2*(k+1)) (k+1) / ((k:ℂ)+2) / 2^k
noncomputable def right2 (k : ℕ) := ksC k / 2^(2*k)

theorem paired0 : momentPair 0 left0 right0 := by
  refine ⟨?_, by norm_num [left0,ksN], by norm_num [right0,ksN], ?_, ?_⟩
  · intro k
    simpa using cnz k 1
  · intro k
    rw [left0, cShift, left0, pow_succ]
    have hk : (k:ℂ)+1 ≠ 0 := by simpa using cnz k 1
    field_simp
    ring
  · intro k
    rw [right0, cShift, right0, show 2*(k+1) = 2*k+2 by omega, pow_add]
    have hk : (k:ℂ)+1 ≠ 0 := by simpa using cnz k 1
    field_simp
    ring

theorem paired1 : momentPair 1 left1 right1 := by
  refine ⟨?_, by norm_num [left1], by norm_num [right1], ?_, ?_⟩
  · intro k
    exact_mod_cast (show k + 1 + 1 ≠ 0 by omega)
  · intro k
    have hk : (k:ℂ)+1 ≠ 0 := by simpa using cnz k 1
    have h2 : (k:ℂ)+1+1 ≠ 0 := by exact_mod_cast (show k + 1 + 1 ≠ 0 by omega)
    rw [left1, left1, Nat.cast_succ, pow_succ]
    field_simp
    ring
  · intro k
    have hk : 2*(k:ℂ)+1 ≠ 0 := by exact_mod_cast (show 2*k+1 ≠ 0 by omega)
    have h2 : 2*((k:ℂ)+1)+1 ≠ 0 := by exact_mod_cast (show 2*(k+1)+1 ≠ 0 by omega)
    rw [right1, right1, Nat.cast_succ]
    field_simp
    ring

theorem paired2 : momentPair 2 left2 right2 := by
  refine ⟨?_, by norm_num [left2,ksN], by norm_num [right2,ksC], ?_, ?_⟩
  · intro k
    exact_mod_cast (show k + 2 + 1 ≠ 0 by omega)
  · intro k
    have h2 : (k:ℂ)+2 ≠ 0 := by simpa using cnz k 2
    have h3 : (k:ℂ)+1+2 ≠ 0 := by exact_mod_cast (show k+1+2 ≠ 0 by omega)
    rw [left2, left2, cShift (k+1), Nat.cast_succ, pow_succ,
      show (k:ℂ)+1+1 = (k:ℂ)+2 by ring]
    field_simp
    ring
  · intro k
    have hk : (k:ℂ)+1 ≠ 0 := by simpa using cnz k 1
    have h2 : (k:ℂ)+2 ≠ 0 := by simpa using cnz k 2
    rw [right2, right2, ksC, ksC]
    change _ * (ksN (2*(k+1)) (k+1) / _ / _) = _
    rw [cShift, Nat.cast_succ, show 2*(k+1) = 2*k+2 by omega, pow_add,
      show (k:ℂ)+1+1 = (k:ℂ)+2 by ring, ksN]
    field_simp
    ring

theorem left2C (k : ℕ) : left2 k = ksC (k+1) / 2^k := by
  rw [left2, ksC, ksN, Nat.cast_succ, show (k:ℂ)+1+1 = k+2 by ring]

theorem kyEven (k : ℕ) : kyP (-2*(k:ℤ)) = ((2:ℂ)^(2*k))⁻¹ := by
  rw [kyP, neg_mul, zpow_neg, show 2*(k:ℤ) = ((2*k : ℕ):ℤ) by push_cast; rfl, zpow_natCast]

theorem prove_claim_20 : Audit.A3984.claim_20 := by
  intro n x
  refine ⟨momentShift paired1 n x, ?_⟩
  have ha : left2 = (fun k => kxP k * ksN (2*(k+1)) (k+1) / ((k:ℂ)+2)) := by
    funext k
    simp only [left2, kxP, zpow_neg, zpow_natCast]
    ring
  have hb : right2 = (fun k => kxP (2*k) * ksN (2*k) k / ((k:ℂ)+1)) := by
    funext k
    simp only [right2, ksC, ksN, kxP, zpow_neg, zpow_natCast]
    ring
  rw [← ha, ← hb]
  exact momentShift paired2 n x

theorem prove_claim_24 : Audit.A3984.claim_24 := by
  intro n x
  have h (v : ℂ) (a b : ℕ → ℂ) (hp : momentPair v a b) := momentExpand hp n (1-x) 1
  simp only [sub_sub_cancel, one_pow, mul_one] at h
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply Eq.trans _ (Eq.trans (h _ _ _ paired0) _)
    · apply sum_congr rfl
      intro k _
      simp only [kyP, zpow_neg, zpow_natCast, left0]
      ring
    · apply sum_congr rfl
      intro k _
      rw [right0, kyEven]
      ring
  · apply Eq.trans _ (Eq.trans (h _ _ _ paired1) _)
    · exact sum_congr rfl fun _ _ => by unfold left1; ring
    · exact sum_congr rfl fun _ _ => by unfold right1; ring
  · apply Eq.trans _ (Eq.trans (h _ _ _ paired2) _)
    · apply sum_congr rfl
      intro k _
      simp only [kyP, zpow_neg, zpow_natCast, left2C]
      ring
    · apply sum_congr rfl
      intro k _
      rw [right2, kyEven]
      ring

theorem evenIdentity {v : ℂ} {a b : ℕ → ℂ} (h : momentPair v a b) (n : ℕ) :
    ∑ k ∈ range (n/2+1), ksN n (2*k) * b k = a n := by
  have he := expandMoment (evenMom b) X 1 1 n
  rw [map_one, one_mul, add_comm X, translateMoment h] at he
  simp only [momentX, one_pow, mul_one] at he
  exact (pickEven n b (ksN n)).symm.trans he.symm

theorem prove_claim_28 : Audit.A3984.claim_28 := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · rw [kyP, zpow_neg, zpow_natCast]
    apply Eq.trans _ (Eq.trans (evenIdentity paired0 n) _)
    · exact sum_congr rfl fun k _ => by rw [kyEven, right0]; ring
    · rw [left0]; ring
  · apply Eq.trans _ (evenIdentity paired1 n)
    exact sum_congr rfl fun k _ => by rw [right1]; ring
  · apply Eq.trans _ (Eq.trans (evenIdentity paired2 n) _)
    · exact sum_congr rfl fun k _ => by rw [kyEven, right2, ksC]; unfold ksN; ring
    · rw [left2, cShift, kyP, zpow_add₀ (by norm_num : (2:ℂ) ≠ 0), zpow_neg,
        zpow_natCast, zpow_one, ksN, ksC]
      ring

theorem mixedMoment {v : ℂ} {a b : ℕ → ℂ} (h : momentPair v a b) (m n : ℕ) :
    ∑ k ∈ range (n+1), (-1:ℂ)^k * ksN n k * a (k+m) =
      (-1:ℂ)^n * ∑ j ∈ range (m+1), ksN m j * evenMom b (j+n) := by
  let E := momentFunc (evenMom b)
  calc
    _ = E (((C (-1)*(1+X)+1)^n)*(1+X)^m) := by
      rw [add_pow, sum_mul, map_sum]
      refine sum_congr rfl ?_
      intro k _
      rw [one_pow, mul_one, mul_pow, ← map_pow, ← C_eq_natCast,
        show C ((-1:ℂ)^k) * (1+X)^k * C (n.choose k : ℂ)*(1+X)^m =
          C ((-1:ℂ)^k * ksN n k) * (1+X)^(k+m) by rw [ksN, map_mul, pow_add]; ring]
      unfold E
      rw [momentC, translateMoment h]
    _ = _ := by
      rw [show C (-1:ℂ)*(1+X)+1 = C (-1)*X by rw [map_neg, map_one]; ring,
        mul_pow, ← map_pow, mul_assoc, mul_comm (X^n), add_comm 1 X, add_pow X 1 m]
      unfold E
      rw [momentC, sum_mul, map_sum]
      congr 1
      refine sum_congr rfl ?_
      intro j _
      rw [one_pow, mul_one, ← C_eq_natCast, mul_comm (X^j), mul_assoc, ← pow_add, momentC,
        momentX, ksN]

theorem pickOdd (n : ℕ) (b f : ℕ → ℂ) :
    ∑ k ∈ range (n+1), f k * evenMom b (k+1) =
      ∑ k ∈ Icc 1 ((n+1)/2), f (2*k-1) * b k := by
  simp only [evenMom, mul_ite, mul_zero, ← sum_filter]
  symm
  apply sum_bij (fun k _ => 2*k-1)
  · simp only [mem_Icc, mem_range, mem_filter]
    omega
  · simp only [mem_Icc]
    omega
  · simp only [mem_filter, mem_range, mem_Icc]
    intro i hi
    exact ⟨(i+1)/2, by omega, by omega⟩
  · intro i hi
    rw [mem_Icc] at hi
    rw [show (2*i-1+1)/2 = i by omega]

theorem oddIdentity {v : ℂ} {a b : ℕ → ℂ} (h : momentPair v a b) (n : ℕ) :
    ∑ k ∈ Icc 1 ((n+1)/2), ksN n (2*k-1) * b k = a (n+1) - a n := by
  have he := mixedMoment h n 1
  rw [pickOdd, sum_range_succ, sum_range_one, zero_add, add_comm 1 n] at he
  simp only [pow_zero, pow_one, ksN, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one] at he
  unfold ksN
  linear_combination he

theorem prove_claim_6 : Audit.A3984.claim_6 := by
  intro n
  constructor
  · apply Eq.trans _ (Eq.trans (oddIdentity paired1 n) _)
    · exact sum_congr rfl fun _ _ => by rw [right1]; ring
    · rw [left1, left1, Nat.cast_succ, show (n:ℂ)+1+1 = n+2 by ring]
  · have he := congrArg (fun x : ℂ => 2^n*x) (oddIdentity paired2 n)
    rw [mul_sum] at he
    apply Eq.trans _ (Eq.trans he _)
    · refine sum_congr rfl ?_
      intro k _
      rw [zpow_sub₀ (by norm_num : (2:ℂ) ≠ 0), zpow_natCast,
        show 2*(k:ℤ) = ((2*k : ℕ):ℤ) by push_cast; rfl, zpow_natCast, right2]
      ring
    · rw [left2C, left2C, pow_succ]
      field_simp

theorem evenShift (b : ℕ → ℂ) (r j : ℕ) :
    evenMom b (j+2*r) = evenMom (fun k => b (k+r)) j := by
  unfold evenMom
  rw [show (j+2*r)/2 = j/2+r by omega]
  split_ifs <;> first | rfl | omega

theorem generalSum (n m : ℕ) :
    kgeneralS m n = if 2 ∣ n then
      ∑ k ∈ range (m/2+1), ksN m (2*k) / (2*(k:ℂ)+n+1)
    else -(∑ k ∈ Icc 1 ((m+1)/2), ksN m (2*k-1) / (2*(k:ℂ)+n)) := by
  have he : kgeneralS m n = (-1:ℂ)^n * ∑ j ∈ range (m+1), ksN m j * evenMom right1 (j+n) := by
    apply Eq.trans _ (mixedMoment paired1 m n)
    unfold kgeneralS
    refine sum_congr rfl ?_
    intro k _
    rw [left1, Nat.cast_add]
    ring
  rw [he]
  split
  · next h =>
    obtain ⟨r, rfl⟩ := h
    simp_rw [evenShift right1 r]
    rw [pow_mul, neg_sq, one_pow, one_pow, one_mul, pickEven]
    apply sum_congr rfl
    intro k _
    rw [right1]
    push_cast
    ring
  · next h =>
    obtain ⟨r, hr⟩ := show ∃ r, n = 2*r+1 from ⟨n/2, by omega⟩
    subst n
    simp_rw [show ∀ j, j+(2*r+1) = (j+1)+2*r by intro j; omega, evenShift right1 r]
    rw [pow_succ, pow_mul, neg_sq, one_pow, one_pow, one_mul, neg_one_mul, pickOdd]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [right1]
    push_cast
    ring

theorem prove_claim_7 : Audit.A3984.claim_7 := by
  intro n
  refine ⟨generalSum n, ?_, ?_⟩
  · rw [generalSum]
    norm_num [ksN]
  · rw [generalSum]
    norm_num [ksN, show Icc (1:ℕ) 1 = {1} by simp]
    ring_nf

theorem paritySum (n : ℕ) (f : ℕ → ℂ) :
    ∑ k ∈ range (n+1), f k = (∑ k ∈ range (n/2+1), f (2*k)) +
      (∑ k ∈ Icc 1 ((n+1)/2), f (2*k-1)) := by
  have he := pickEven n (fun _ => 1) f
  have ho := pickOdd n (fun _ => 1) f
  simp only [mul_one] at he ho
  rw [← he, ← ho, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  unfold evenMom
  split_ifs <;> first | omega | ring

theorem signedHarmonic (n : ℕ) :
    (∑ k ∈ range (n+1), ksN n k * (-1:ℂ)^k / (k+1:ℂ)) = 1 / (n+1:ℂ) := by
  have he := momentExpand paired1 n (-1/2) (1/2)
  rw [show (1:ℂ)/2 - -1/2 = 1 by norm_num] at he
  simp only [one_pow, mul_one] at he
  apply Eq.trans _ (Eq.trans he _)
  · apply sum_congr rfl
    intro k _
    rw [left1, div_pow]
    field_simp
  · calc
      _ = (1/2:ℂ)^n * ∑ k ∈ range (n/2+1), ksN n (2*k) * right1 k := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        rw [show -1/(2:ℂ) = -(1/2) by ring,
          (even_two_mul k).neg_pow, mul_assoc _ ((1/2:ℂ)^(2*k)), ← pow_add,
          Nat.add_sub_of_le (by rw [mem_range] at hk; omega), mul_comm]
      _ = _ := by rw [evenIdentity paired1, left1, div_pow, one_pow]; field_simp

theorem oddAtOne (n : ℕ) :
    (∑ k ∈ Icc 1 ((n+1)/2), ksN n (2*k-1) / (k:ℂ)) =
      2 * ((2:ℂ)^n - 1) / ((n:ℂ)+1) := by
  have he := signedHarmonic n
  rw [paritySum] at he
  have hev : ∑ k ∈ range (n/2+1), ksN n (2*k) * (-1:ℂ)^(2*k) / (((2*k:ℕ):ℂ)+1) = left1 n := by
    apply Eq.trans _ (evenIdentity paired1 n)
    apply sum_congr rfl
    intro k _
    rw [(even_two_mul k).neg_pow, one_pow, mul_one, right1]
    push_cast
    ring
  rw [hev, left1] at he
  calc
    _ = (-2) * ∑ k ∈ Icc 1 ((n+1)/2),
        ksN n (2*k-1) * (-1:ℂ)^(2*k-1) / (((2*k-1:ℕ):ℂ)+1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      have hk' := (mem_Icc.mp hk).1
      rw [show (-1:ℂ)^(2*k-1) = -1 by
        rw [show 2*k-1 = 2*(k-1)+1 by omega, pow_succ, (even_two_mul _).neg_pow, one_pow, one_mul],
        Nat.cast_sub (by omega : 1 ≤ 2*k)]
      push_cast
      rw [sub_add_cancel]
      ring
    _ = _ := by
      rw [eq_sub_of_add_eq' he]
      ring

theorem translateTwo (n : ℕ) :
    ∑ k ∈ range (n/2+1), ksN n (2*k) * (kyP ((n:ℤ)-2*(k:ℤ)+1) - (2:ℂ)^(2*k+1)) /
      (2*(k:ℂ)+1) =
    ∑ k ∈ Icc 1 ((n+1)/2), ksN n (2*k-1) * kyP (2*(k:ℤ)-1) / (k:ℂ) := by
  have he := momentExpand paired1 n 1 2
  rw [show (2:ℂ)-1 = 1 by norm_num, paritySum] at he
  simp only [one_pow, mul_one] at he
  calc
    _ = 2 * ((∑ k ∈ range (n/2+1), ksN n (2*k) * right1 k * (2:ℂ)^(n-2*k)) -
        ∑ k ∈ range (n/2+1), ksN n (2*k)*left1 (2*k)) := by
      rw [← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      have hc : (n:ℤ)-2*k+1 = ((n-2*k+1 : ℕ):ℤ) := by omega
      rw [kyP, hc, zpow_natCast, right1, left1, pow_succ, pow_succ]
      push_cast
      ring
    _ = _ := by
      rw [← he, add_sub_cancel_left, mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [mem_Icc] at hk
      rw [kyP, show 2*(k:ℤ)-1 = ((2*k-1:ℕ):ℤ) by omega, zpow_natCast,
        left1, Nat.cast_sub (by omega : 1 ≤ 2*k)]
      push_cast
      rw [sub_add_cancel]
      ring

theorem kySplit {n k : ℕ} (h : k ≤ n) :
    kyP ((n:ℤ)-2*(k:ℤ)) = (2:ℂ)^(n-k)/2^k := by
  rw [kyP, show (n:ℤ)-2*(k:ℤ) = ((n-k:ℕ):ℤ) - k by omega,
    zpow_sub₀ (by norm_num : (2:ℂ) ≠ 0), zpow_natCast, zpow_natCast]

theorem kyQuad {n k : ℕ} (h : 2*k ≤ n) :
    kyP ((n:ℤ)-4*(k:ℤ)) = (2:ℂ)^(n-2*k)/2^(2*k) := by
  rw [show (n:ℤ)-4*(k:ℤ) = (n:ℤ)-2*((2*k:ℕ):ℤ) by omega, kySplit h]

theorem left2Ratio (k : ℕ) : left2 k = 2*kyH k*ksC k/2^k := by
  rw [left2, cShift, kyH, ksC, ksN]
  ring

theorem negExpansion {v : ℂ} {a b : ℕ → ℂ} (h : momentPair v a b) (n : ℕ) :
    ∑ k ∈ range (n+1), ksN n k * a k * (-1:ℂ)^k * 2^(n-k) =
      ∑ k ∈ range (n/2+1), ksN n (2*k) * b k := by
  have e := momentExpand h n (-1) 1
  rw [show (1:ℂ)- -1 = 2 by norm_num] at e
  simp only [pow_mul, neg_sq, one_pow, mul_one] at e
  exact e

theorem prove_claim_27 : Audit.A3984.claim_27 := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · apply Eq.trans _ (Eq.trans (negExpansion paired0 n) _)
    · refine sum_congr rfl ?_
      intro k hk
      rw [kySplit (Nat.le_of_lt_succ (mem_range.mp hk)), left0]
      ring
    · exact sum_congr rfl fun k _ => by rw [right0, kyEven]; ring
  · intro hn
    have hp : (2:ℂ)^n - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hn).ne'
    rw [oddAtOne, kyP, zpow_sub₀ (by norm_num : (2:ℂ) ≠ 0), zpow_natCast, zpow_one]
    apply Eq.trans _ (Eq.trans (evenIdentity paired1 n) _)
    · exact sum_congr rfl fun k _ => by rw [right1]; ring
    · rw [left1]
      field_simp
  · apply Eq.trans _ (Eq.trans (negExpansion paired2 n) _)
    · refine sum_congr rfl ?_
      intro k hk
      rw [show kyP ((n:ℤ)-2*(k:ℤ)+1) = kyP ((n:ℤ)-2*(k:ℤ))*2 by
        rw [kyP, kyP, zpow_add₀ (by norm_num : (2:ℂ) ≠ 0), zpow_one],
        kySplit (Nat.le_of_lt_succ (mem_range.mp hk)), left2Ratio]
      ring
    · exact sum_congr rfl fun k _ => by rw [right2, kyEven]; ring

theorem posExpansion {v : ℂ} {a b : ℕ → ℂ} (h : momentPair v a b) (n : ℕ) :
    ∑ k ∈ range (n+1), ksN n k * a k =
      ∑ k ∈ range (n/2+1), ksN n (2*k) * b k * 2^(n-2*k) := by
  have e := momentExpand h n 1 2
  rw [show (2:ℂ)-1 = 1 by norm_num] at e
  simpa only [one_pow, mul_one] using e

theorem prove_claim_29 : Audit.A3984.claim_29 := by
  intro n
  refine ⟨?_, translateTwo n, ?_⟩
  · apply Eq.trans _ (Eq.trans (posExpansion paired0 n) _)
    · exact sum_congr rfl fun k _ => by rw [left0, kyP, zpow_neg, zpow_natCast]; ring
    · refine sum_congr rfl ?_
      intro k hk
      rw [mem_range] at hk
      rw [right0, kyQuad (by omega : 2*k ≤ n)]
      ring
  · apply Eq.trans _ (Eq.trans (posExpansion paired2 n) _)
    · refine sum_congr rfl ?_
      intro k _
      rw [left2Ratio, kyP, zpow_add₀ (by norm_num : (2:ℂ) ≠ 0), zpow_neg, zpow_natCast, zpow_one]
      ring
    · refine sum_congr rfl ?_
      intro k hk
      rw [mem_range] at hk
      rw [right2, kyQuad (by omega : 2*k ≤ n)]
      ring

noncomputable def cap (v : ℂ) (k : ℕ) := Complex.Gamma ((k:ℂ)+v+1)

theorem okHalf {v : ℂ} (h : ksOk v) : ksOk (v/2) := by
  intro j hj
  apply h (2*j+1)
  push_cast
  linear_combination 2 * hj

theorem okArg {v : ℂ} (h : ksOk v) (k : ℕ) : (k:ℂ)+v+1 ≠ 0 := by
  intro he
  exact h k (by linear_combination he)

theorem capNe {v : ℂ} (h : ksOk v) (k : ℕ) : cap v k ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro j hj
  apply h (k+j)
  push_cast
  linear_combination hj

theorem capNext {v : ℂ} (h : ksOk v) (k : ℕ) :
    cap v (k+1) = ((k:ℂ)+v+1)*cap v k := by
  rw [cap, cap, Nat.cast_succ, show (k:ℂ)+1+v+1 = (k:ℂ)+v+1+1 by ring,
    Complex.Gamma_add_one _ (okArg h k)]

noncomputable def genA (v : ℂ) (k : ℕ) :=
  cap v (2*k) * cap (v/2) 0 / (cap (v/2) k * cap v k * 2^k)

noncomputable def genB (v : ℂ) (k : ℕ) :=
  ksN (2*k) k * cap (v/2) 0 * (k.factorial:ℂ) / (cap (v/2) k * 2^(2*k))

theorem genPair {v : ℂ} (h : ksOk v) : momentPair v (genA v) (genB v) := by
  have hh := okHalf h
  have h0 := capNe h 0
  have hh0 := capNe hh 0
  refine ⟨okArg h, ?_, ?_, ?_, ?_⟩
  · simp only [genA, mul_zero, pow_zero, mul_one]
    field_simp
  · norm_num [genB, ksN, hh0]
  · intro k
    rw [genA, genA, show 2*(k+1) = 2*k+1+1 by omega, capNext h, capNext h (2*k),
      capNext hh, capNext h k, pow_succ]
    have hn := capNe h k
    have hm := capNe hh k
    have hx := okArg h k
    have hy : 2*(k:ℂ)+v+2 ≠ 0 := by
      intro he
      exact okArg hh k (by linear_combination he/2)
    push_cast
    rw [show (k:ℂ)+v/2+1 = (2*k+v+2)/2 by ring]
    field_simp
    apply (div_eq_iff (show (k:ℂ)*2+v+2 ≠ 0 by rwa [mul_comm])).mpr
    ring
  · intro k
    rw [genB, genB, cShift, Nat.factorial_succ, capNext hh,
      show 2*(k+1) = 2*k+2 by omega, pow_add]
    have hn := capNe hh k
    have hk : (k:ℂ)+1 ≠ 0 := by simpa using cnz k 1
    have hy : 2*(k:ℂ)+v+2 ≠ 0 := by
      intro he
      exact okArg hh k (by linear_combination he/2)
    push_cast
    field_simp

theorem centralCap (v : ℂ) (k : ℕ) :
    ksB (2*(k:ℂ)+v) ((2*(k:ℂ)+v)/2) =
      cap v (2*k) / (cap (v/2) k * cap (v/2) k) := by
  unfold ksB cap
  push_cast
  rw [show (2*(k:ℂ)+v)/2+1 = k+v/2+1 by ring,
    show 2*(k:ℂ)+v-(2*k+v)/2+1 = k+v/2+1 by ring]

theorem genAeq {v : ℝ} (h : ksOk v) (k : ℕ) :
    genA v k = kgeneralF v k / 2^k := by
  have hn := capNe (okHalf h) k
  have hb := centralCap (v:ℂ) k
  have hd : ksB ((k:ℂ)+v) (v/2) = cap v k / (cap (v/2) 0 * cap (v/2) k) := by
    unfold ksB cap
    rw [Nat.cast_zero, zero_add, show (k:ℂ)+v-v/2+1 = k+v/2+1 by ring]
  rw [genA, kgeneralF, hb, hd, div_div_eq_mul_div]
  have hv := capNe h k
  field_simp

theorem genBeq (v : ℂ) (k : ℕ) : genB v k =
    ksN (2*k) k / 2^(2*k) / ksB ((2*(k:ℂ)+v)/2) (v/2) := by
  have he : ksB ((2*(k:ℂ)+v)/2) (v/2) =
      cap (v/2) k / (cap (v/2) 0 * (k.factorial:ℂ)) := by
    unfold ksB cap
    rw [Nat.cast_zero, zero_add, show (2*(k:ℂ)+v)/2-v/2+1 = k+1 by ring,
      Complex.Gamma_nat_eq_factorial, show (2*(k:ℂ)+v)/2+1 = k+v/2+1 by ring]
  rw [he, genB, div_div_eq_mul_div]
  ring

theorem prove_claim_4 : Audit.A3984.claim_4 := by
  intro n v hv
  apply Eq.trans _ (Eq.trans (momentInvert (genPair hv) n) _)
  · exact sum_congr rfl fun k _ => by rw [genAeq hv]; ring
  · rw [evenMom]
    split
    · next he =>
      obtain ⟨k,rfl⟩ := he
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), genBeq]
      push_cast
      rfl
    · rfl

theorem prove_claim_19 : Audit.A3984.claim_19 := by
  intro n x v hv
  apply Eq.trans _ (Eq.trans (momentShift (genPair hv) n x) _)
  · unfold kxL
    refine sum_congr rfl ?_
    intro k _
    dsimp only
    rw [genAeq hv, kgeneralF, kxP, zpow_neg, zpow_natCast]
    ring
  · unfold kxE
    refine sum_congr rfl ?_
    intro k _
    dsimp only
    have he : ksB ((2*(k:ℂ)+v)/2) ((v:ℂ)/2) = ksB ((2*(k:ℂ)+v)/2) k := by
      unfold ksB
      rw [show (2*(k:ℂ)+v)/2 - v/2 + 1 = k+1 by ring,
        show (2*(k:ℂ)+v)/2 - k + 1 = v/2+1 by ring,
        mul_comm (Complex.Gamma ((v:ℂ)/2+1))]
    rw [genBeq, he, kxP, zpow_neg, zpow_natCast]
    ring

noncomputable def halfWeight (v : ℂ) (k : ℕ) := cap v (2*k) / (cap (v/2) k * 2^(2*k))

noncomputable def compCell (v : ℂ) (k j : ℕ) := halfWeight v k * halfWeight v j / cap v (k+j)

theorem halfStep {v : ℂ} (hv : ksOk v) (k : ℕ) :
    2 * halfWeight v (k+1) = (2*(k:ℂ)+v+1) * halfWeight v k := by
  rw [halfWeight, halfWeight, show 2*(k+1) = 2*k+1+1 by omega, capNext hv, capNext hv (2*k),
    capNext (okHalf hv), pow_succ, pow_succ]
  have hn := capNe (okHalf hv) k
  have hy : (k:ℂ)*2+v+2 ≠ 0 := by
    intro he
    exact okArg (okHalf hv) k (by linear_combination he/2)
  push_cast
  field_simp
  apply (div_eq_iff (show 2*(k:ℂ)+v+2 ≠ 0 by rwa [mul_comm])).mpr
  ring

theorem compStep {v : ℂ} (hv : ksOk v) (k j : ℕ) :
    compCell v (k+1) j + compCell v k (j+1) = compCell v k j := by
  unfold compCell
  rw [show k+1+j = k+j+1 by omega, ← Nat.add_assoc, capNext hv]
  have hn := okArg hv (k+j)
  have hc := capNe hv (k+j)
  rw [← add_div, div_eq_iff (mul_ne_zero hn hc)]
  rw [mul_left_comm _ _ (cap v _), div_mul_cancel₀ _ hc]
  push_cast
  linear_combination halfWeight v j / 2 * halfStep hv k + halfWeight v k / 2 * halfStep hv j

theorem compBoundary {v : ℂ} (hv : ksOk v) (k : ℕ) :
    compCell v 0 k = ksB v (v/2) * genA v k / (2:ℂ)^k := by
  have he := centralCap v 0
  simp only [Nat.cast_zero, mul_zero, zero_add] at he
  rw [he, compCell, halfWeight, halfWeight, genA, zero_add, mul_zero, pow_zero, mul_one, two_mul, pow_add]
  have hn := capNe (okHalf hv) 0
  have hm := capNe (okHalf hv) k
  have hc := capNe hv k
  field_simp

theorem compWeightEq {v : ℂ} (hv : ksOk v) {n k : ℕ} (hk : k ≤ n) :
    kcompWeight n k v = (2:ℂ)^(2*n) * (ksN n k * compCell v k (n-k)) := by
  have he : ksB ((n:ℂ)+v) ((2*(k:ℂ)+v)/2) =
      cap v n / (cap (v/2) k * cap (v/2) (n-k)) := by
    unfold ksB cap
    rw [Nat.cast_sub hk, show (n:ℂ)+v-(2*k+v)/2+1 = n-k+v/2+1 by ring,
      show (2*(k:ℂ)+v)/2+1 = k+v/2+1 by ring]
  dsimp only [kcompWeight]
  rw [centralCap, centralCap, he, zpow_neg, zpow_one, inv_div, compCell, halfWeight, halfWeight,
    Nat.add_sub_of_le hk]
  have hp : (2:ℂ)^(2*n) = 2^(2*k)*2^(2*(n-k)) := by
    rw [← pow_add, show 2*k+2*(n-k) = 2*n by omega]
  rw [hp]
  have h1 := capNe (okHalf hv) k
  have h2 := capNe (okHalf hv) (n-k)
  have h3 := capNe hv n
  field_simp

theorem compPower {v : ℂ} (hv : ksOk v) (r : ℂ) (n : ℕ) :
    (∑ k ∈ range (n+1), r^k * kcompWeight n k v) =
    2^(2*n) * momentFunc (compCell v 0) ((C r * (1-X) + X)^n) := by
  rw [add_pow, map_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [compWeightEq hv (Nat.le_of_lt_succ (mem_range.mp hk)), mul_pow, ← map_pow,
    ← C_eq_natCast, mul_comm _ (C (n.choose k : ℂ)), momentC, mul_assoc (C _),
    momentC, momentTable _ (compStep hv), ksN]
  ring

theorem prove_claim_11 : Audit.A3984.claim_11 := by
  intro n v w h
  dsimp only [w] at h ⊢
  have hv : ksOk v := by simpa using (h 0 (Nat.zero_le n)).1.1
  have he := compPower hv 1 n
  have he0 := compBoundary hv 0
  rw [(genPair hv).2.1, pow_zero, mul_one, div_one] at he0
  have h0 : momentFunc (compCell v 0) 1 = ksB v (v/2) := by
    simpa only [pow_zero] using (momentX (compCell v 0) 0).trans he0
  simpa only [one_pow, one_mul, map_one, sub_add_cancel, h0] using he

theorem compAlternating {v : ℂ} (hv : ksOk v) (n : ℕ) :
    momentFunc (compCell v 0) ((C (-1) * (1-X) + X)^n) =
      ksB v (v/2) * evenMom (genB v) n := by
  rw [show C (-1:ℂ)*(1-X)+X = C 2*X + C (-1) by
    rw [map_neg, map_one, map_ofNat]; ring, expandMoment]
  have he := momentInvert (genPair hv) n
  have hsign : (-1:ℂ)^n * evenMom (genB v) n = evenMom (genB v) n := by
    unfold evenMom
    split
    · next hd => rw [(even_iff_two_dvd.mpr hd).neg_pow, one_pow, one_mul]
    · rw [mul_zero]
  conv_rhs => rw [← hsign, ← he, mul_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hn := Nat.le_of_lt_succ (mem_range.mp hk)
  have hs : (-1:ℂ)^n * (-1)^k = (-1)^(n-k) := by
    rw [← pow_add, show n+k = (n-k)+2*k by omega, pow_add, (even_two_mul k).neg_pow,
      one_pow, mul_one]
  rw [momentX, compBoundary hv, mul_assoc (ksN n k), div_mul_cancel₀ _ (by norm_num : (2:ℂ)^k ≠ 0)]
  rw [← hs]
  ring

theorem prove_claim_10 : Audit.A3984.claim_10 := by
  intro n v w h _
  dsimp only [w] at h ⊢
  have hv : ksOk v := by simpa using (h 0 (Nat.zero_le n)).1.1
  rw [compPower hv, compAlternating hv, evenMom]
  split
  · next hd =>
    obtain ⟨k,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), genBeq, zpow_neg, zpow_one,
      two_mul (2*k), pow_add]
    push_cast
    field_simp
  · rw [mul_zero, mul_zero]

end Sub.S7765
