import Mathlib
import Audit.A3984

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7997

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

noncomputable def halfWeight (v : ℂ) (k : ℕ) := cap v (2*k) / (cap (v/2) k * 2^(2*k))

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

theorem binNat {a b : ℕ} (h : b ≤ a) : ksB a b = ksN a b := by
  rw [ksB, ksN, Nat.cast_choose ℂ h, ← Nat.cast_sub h,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial]

theorem centralNat (k : ℕ) : ksB (2*(k:ℂ)) (2*(k:ℂ)/2) = ksN (2*k) k := by
  rw [show 2 * (k:ℂ)/2 = k by ring, show 2*(k:ℂ) = ((2*k : ℕ):ℂ) by push_cast; rfl]
  exact binNat (by omega)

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

noncomputable def simCoeff (n k : ℕ) := ksN n k * ksN (n+k) k

noncomputable def simPoly (n : ℕ) := ∑ k ∈ range (n+1), C (simCoeff n k)*X^k

theorem simPolyCoeff (n k : ℕ) : (simPoly n).coeff k = simCoeff n k := by
  rw [simPoly,finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,sum_ite_eq]
  split
  · rfl
  · next h =>
    rw [mem_range] at h
    simp [simCoeff,ksN,Nat.choose_eq_zero_of_lt (by omega : n < k)]

theorem rodrigues (n : ℕ) :
    derivative^[n] (((1+X)^n * X^n):ℂ[X]) = C (n.factorial:ℂ) * simPoly n := by
  ext k
  rw [coeff_iterate_derivative,coeff_mul_X_pow,coeff_one_add_X_pow,
    Nat.descFactorial_eq_factorial_mul_choose, nsmul_eq_mul, coeff_C_mul, simPolyCoeff,
    simCoeff, ksN, ksN]
  have he : (k+n).choose n = (n+k).choose k := by
    rw [← Nat.choose_symm (Nat.le_add_left n k), Nat.add_sub_cancel, add_comm]
  rw [he,Nat.cast_mul]
  ring

theorem reflectedDerivative (n : ℕ) (p : ℂ[X]) :
    derivative^[n] (p.comp (-1-X)) = (-1 : ℂ[X])^n * (derivative^[n] p).comp (-1-X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, derivative_mul, derivative_comp,
      derivative_sub,derivative_neg,derivative_one,derivative_X, Function.iterate_succ_apply']
    rw [derivative_pow, derivative_neg, derivative_one]
    ring

theorem simonsIdentity (n : ℕ) :
    kpolyId (range (n+1)) (range (n+1)) (fun k => (-1:ℂ)^(n-k)*simCoeff n k)
      (simCoeff n) id id := by
  intro t
  have hr := reflectedDerivative n ((1+X)^n * X^n)
  have he : (((1+X)^n*X^n):ℂ[X]).comp (-1-X) = (1+X)^n * X^n := by
    apply Polynomial.funext
    intro y
    simp only [eval_comp, eval_mul, eval_pow, eval_X, eval_add, eval_sub, eval_neg, eval_one]
    rw [← mul_pow, ← mul_pow]
    ring
  rw [he,rodrigues] at hr
  have ht := congrArg (Polynomial.eval t) hr
  simp only [eval_mul,eval_C,eval_pow,eval_neg,eval_one,eval_comp,eval_sub,eval_X] at ht
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hs : (simPoly n).eval t = (-1:ℂ)^n * (simPoly n).eval (-1-t) := by
    apply mul_left_cancel₀ hn
    rw [ht]
    ring
  simp only [simPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] at hs
  simp only [id]
  rw [hs,mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  rw [mem_range] at hk
  have hsign : (-1:ℂ)^(n-k) = (-1)^n * (-1)^k := by
    rw [← pow_add,show n+k=n-k+2*k by omega,pow_add,(even_two_mul k).neg_pow,one_pow,mul_one]
  rw [hsign]
  rw [show (-1:ℂ)-t = -1*(1+t) by ring,mul_pow]
  ring

theorem prove_claim_31 : Audit.A3984.claim_31 := by
  intro n
  have he {v : ℂ} {a b : ℕ → ℂ} (h : momentPair v a b) := momentExpand h n 2 1
  simp only [show (1:ℂ)-2 = -1 by norm_num,one_pow,mul_one] at he
  refine ⟨?_,?_,?_⟩
  · apply Eq.trans _ (Eq.trans (he paired0) _)
    · refine sum_congr rfl ?_
      intro k _
      rw [left0,kzD,kzA]
      field_simp
    · refine sum_congr rfl ?_
      intro k _
      have h := Nat.choose_mul (n := n) (show k ≤ 2*k by omega)
      rw [show 2*k-k = k by omega] at h
      rw [right0,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))]
      unfold ksN
      exact_mod_cast h
  · apply Eq.trans _ (Eq.trans (he paired1) _)
    · exact sum_congr rfl fun k _ => by rw [kzA,left1,two_mul k,pow_add]; ring
    · exact sum_congr rfl fun k _ => by rw [right1]; ring
  · apply Eq.trans _ (Eq.trans (he paired2) _)
    · refine sum_congr rfl ?_
      intro k _
      rw [left2,cShift,ksC,kzA]
      unfold ksN
      field_simp
    · exact sum_congr rfl fun k _ => by rw [right2,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))]

theorem simonsMoments {v : ℂ} {a b : ℕ → ℂ} (h : momentPair v a b) (n : ℕ) :
    (∑ k ∈ range (n+1), (-1:ℂ)^(n-k) * simCoeff n k * a k) =
      ∑ k ∈ range (n/2+1), simCoeff n (2*k) * b k := by
  have he : (∑ k ∈ range (n+1), C ((-1:ℂ)^(n-k)*simCoeff n k)*(1+X)^k) = simPoly n := by
    apply Polynomial.funext
    intro t
    simp only [simPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X]
    exact simonsIdentity n t
  have hm := congrArg (momentFunc (evenMom b)) he
  simp only [simPoly,map_sum,momentC,translateMoment h,momentX] at hm
  exact hm.trans (pickEven n b _)

theorem prove_claim_34 : Audit.A3984.claim_34 := by
  intro n
  constructor
  · intro v hv
    apply Eq.trans _ (Eq.trans (simonsMoments (genPair hv) n) _)
    · refine sum_congr rfl ?_
      intro k _
      rw [genAeq hv,kzS,simCoeff,kgeneralF,kzH,zpow_neg,zpow_natCast]
      ring
    · refine sum_congr rfl ?_
      intro k _
      rw [genBeq,kzS,kzD,simCoeff,zpow_neg,zpow_natCast]
      ring
  · apply Eq.trans _ (Eq.trans (simonsMoments paired0 n) _)
    · refine sum_congr rfl ?_
      intro k _
      rw [left0,kzS,kzD,simCoeff,zpow_neg,zpow_natCast]
      ring
    · refine sum_congr rfl ?_
      intro k _
      rw [right0,kzS,kzD,simCoeff,zpow_neg,zpow_natCast]
      ring

noncomputable def jointCell (u v : ℂ) (i j : ℕ) :=
  halfWeight u i * halfWeight v j / cap ((u+v)/2) (i+j)

theorem jointStep {u v : ℂ} (hu : ksOk u) (hv : ksOk v) (h : ksOk ((u+v)/2)) (i j : ℕ) :
    jointCell u v (i+1) j + jointCell u v i (j+1) = jointCell u v i j := by
  unfold jointCell
  rw [show i+1+j=i+j+1 by omega,← Nat.add_assoc,capNext h]
  have hn := okArg h (i+j)
  have hc := capNe h (i+j)
  rw [← add_div, div_eq_iff (mul_ne_zero hn hc)]
  rw [mul_left_comm _ _ (cap _ _), div_mul_cancel₀ _ hc]
  push_cast
  linear_combination halfWeight v j / 2 * halfStep hu i + halfWeight u i / 2 * halfStep hv j

theorem jointFormula {u v : ℂ} (hu : ksOk u) (hv : ksOk v) (h : ksOk ((u+v)/2)) (i j : ℕ) :
    jointCell u v i j =
      kzH (2*(i:ℂ)+u) * kzH (2*(j:ℂ)+v) /
        ksB ((2*((i:ℂ)+j)+u+v)/2) ((2*(j:ℂ)+v)/2) / 2^(2*(i+j)) := by
  have hd : ksB ((2*((i:ℂ)+j)+u+v)/2) ((2*(j:ℂ)+v)/2) =
      cap ((u+v)/2) (i+j) / (cap (v/2) j * cap (u/2) i) := by
    unfold ksB cap
    rw [Nat.cast_add, show (2*((i:ℂ)+j)+u+v)/2 + 1 = (i:ℂ)+j+(u+v)/2+1 by ring,
      show (2*(j:ℂ)+v)/2+1 = j+v/2+1 by ring,
      show (2*((i:ℂ)+j)+u+v)/2 - (2*(j:ℂ)+v)/2 + 1 = i+u/2+1 by ring]
  have h1 := capNe (okHalf hu) i
  have h2 := capNe (okHalf hv) j
  have h3 := capNe h (i+j)
  rw [hd,kzH,kzH,centralCap,centralCap,jointCell,halfWeight,halfWeight,
    show 2*(i+j) = 2*i+2*j by omega,pow_add,div_div_eq_mul_div]
  field_simp

theorem kzTCell {u v : ℂ} (hu : ksOk u) (hv : ksOk v) (h : ksOk ((u+v)/2)) (n k : ℕ) :
    kzT n k u v = simCoeff n k * jointCell u v k 0 := by
  rw [kzT,jointFormula hu hv h,simCoeff,neg_mul,zpow_neg,
    show 2*(k:ℤ) = ((2*k:ℕ):ℤ) by push_cast; rfl,zpow_natCast]
  simp only [Nat.cast_zero,add_zero,mul_zero,zero_add]
  ring

theorem prove_claim_35 : Audit.A3984.claim_35 := by
  intro n u v hu hv h
  have ht := momentIdentity (simonsIdentity n) _ (jointStep hu hv h)
  have h' : ksOk (((v:ℂ)+u)/2) := by rwa [add_comm]
  have he (k : ℕ) : jointCell u v 0 k = jointCell v u k 0 := by
    rw [jointCell,jointCell,add_comm (u:ℂ),Nat.add_zero,Nat.zero_add,mul_comm]
  simp only [id,he] at ht
  simp_rw [kzTCell hu hv h,kzTCell hv hu h',← mul_assoc]
  exact ht

noncomputable def evenSum (n : ℕ) (s c : ℂ) :=
  ∑ k ∈ range (n/2+1), ksN n (2*k) * s^(2*k) * c^(n-2*k)

noncomputable def oddSum (n : ℕ) (s c : ℂ) :=
  ∑ k ∈ Icc 1 ((n+1)/2), ksN n (2*k-1) * s^(2*k-1) * c^(n-(2*k-1))

theorem binSplit (n : ℕ) (s c : ℂ) :
    evenSum n s c + oddSum n s c = (s+c)^n ∧
    evenSum n s c - oddSum n s c = (-s+c)^n := by
  have h (z : ℂ) : (z+c)^n = ∑ k ∈ range (n+1), ksN n k * z^k * c^(n-k) := by
    rw [add_pow]
    exact sum_congr rfl fun k _ => by unfold ksN; ring
  constructor
  · rw [h]
    exact (paritySum n (fun k => ksN n k*s^k*c^(n-k))).symm
  · rw [h,paritySum,sub_eq_add_neg,oddSum,← sum_neg_distrib]
    apply congrArg₂ (· + ·)
    · exact sum_congr rfl fun k _ => by rw [(even_two_mul k).neg_pow s]
    · refine sum_congr rfl ?_
      intro k hk
      have ho : Odd (2*k-1) := ⟨k-1,by have := (mem_Icc.mp hk).1; omega⟩
      rw [ho.neg_pow]
      ring

theorem doubleSum (n : ℕ) (s c : ℂ) (h : s^2+c^2 = 1) :
    evenSum (2*n) s c = evenSum n (2*s*c) 1 ∧
    oddSum (2*n) s c = oddSum n (2*s*c) 1 := by
  obtain ⟨h1,h2⟩ := binSplit (2*n) s c
  obtain ⟨h3,h4⟩ := binSplit n (2*s*c) 1
  rw [pow_mul,show (s+c)^2 = 2*s*c+1 by linear_combination h,← h3] at h1
  rw [pow_mul,show (-s+c)^2 = -(2*s*c)+1 by linear_combination h,← h4] at h2
  constructor
  · linear_combination (h1+h2)/2
  · linear_combination (h1-h2)/2

theorem evenPoly (n : ℕ) :
    (∑ k ∈ range (n+1), C (ksN (2*n) (2*k))*((1-X)^(n-k)*X^k)) =
    ∑ k ∈ range (n/2+1), C (ksN n (2*k) * 2^(2*k))*((1-X)^k*X^k) := by
  apply Polynomial.funext
  intro x
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (1-x) (by decide : 0 < 2)
  have he := (doubleSum n s c (by rw [hs,hc]; ring)).1
  unfold evenSum at he
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at he
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_sub,eval_one,eval_X]
  apply Eq.trans _ (Eq.trans he _)
  · refine sum_congr rfl ?_
    intro k hk
    rw [← hc,← hs,← pow_mul,← pow_mul,Nat.mul_sub]
    ring
  · refine sum_congr rfl ?_
    intro k _
    rw [← hc,← hs,mul_pow,mul_pow,← pow_mul,← pow_mul, one_pow]
    ring

theorem oddPoly (n : ℕ) :
    (∑ k ∈ Icc 1 n, C (ksN (2*n) (2*k-1))*((1-X)^(n-k+1)*X^(k-1))) =
    ∑ k ∈ Icc 1 ((n+1)/2), C (ksN n (2*k-1) * 2^(2*k-1))*((1-X)^k*X^(k-1)) := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℂ))
  apply Polynomial.funext
  intro x
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (1-x) (by decide : 0 < 2)
  have he := congrArg (fun y : ℂ => s*c*y) (doubleSum n s c (by rw [hs,hc]; ring)).2
  unfold oddSum at he
  rw [show (2*n+1)/2 = n by omega,mul_sum,mul_sum] at he
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_sub,eval_one,eval_X,mul_sum]
  apply Eq.trans _ (Eq.trans he _)
  · refine sum_congr rfl ?_
    intro k hk
    have hh := mem_Icc.mp hk
    rw [← hc,← hs,← pow_mul,← pow_mul]
    rw [show 2*(n-k+1) = 2*n-(2*k-1)+1 by omega,
      show 2*k-1=2*(k-1)+1 by omega, pow_succ c, pow_succ s (2*(k-1))]
    ring
  · refine sum_congr rfl ?_
    intro k hk
    have hh := mem_Icc.mp hk
    rw [← hc,← hs,mul_pow,mul_pow,← pow_mul,← pow_mul,one_pow]
    rw [show c^(2*k) = c^(2*k-1)*c by rw [← pow_succ, show 2*k-1+1=2*k by omega],
      show s^(2*k-1) = s^(2*(k-1))*s by rw [← pow_succ, show 2*(k-1)+1=2*k-1 by omega]]
    ring

theorem okZero : ksOk 0 := by
  intro j h
  have hh := congrArg Complex.re h
  simp at hh
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem jointOK {v : ℂ} (hv : ksOk v) : ksOk ((0+v)/2) := by rw [zero_add]; exact okHalf hv

theorem scaledCell {v : ℂ} (hv : ksOk v) (q : ℂ) (i j n e : ℕ)
    (h : 2*(i+j) ≤ 2*n+e) :
    (2:ℂ)^(2*n) * (q * 2^e * jointCell 0 v i j) =
      q * 2^(2*n+e-2*(i+j)) * kzD i * kzH (2*(j:ℂ)+v) /
        ksB ((2*((i:ℂ)+j)+v)/2) i := by
  rw [jointFormula okZero hv (jointOK hv)]
  simp only [add_zero]
  unfold kzD
  have hs : kzH (2*(i:ℂ)) = ksN (2*i) i := centralNat _
  have he : ksB ((2*((i:ℂ)+j)+v)/2) ((2*(j:ℂ)+v)/2) =
      ksB ((2*((i:ℂ)+j)+v)/2) i := by
    unfold ksB
    rw [show (2*((i:ℂ)+j)+v)/2 - (2*j+v)/2 + 1 = i+1 by ring,
      show (2*((i:ℂ)+j)+v)/2 - i + 1 = (2*j+v)/2+1 by ring,
      mul_comm (Complex.Gamma ((2*(j:ℂ)+v)/2+1))]
  rw [hs, he, pow_sub₀ _ (by norm_num : (2:ℂ) ≠ 0) h, pow_add]
  ring

theorem evenWeighted (n : ℕ) {v : ℂ} (hv : ksOk v) :
    (∑ k ∈ range (n+1), ksN (2*n) (2*k) * kzD (n-k) * kzH (2*(k:ℂ)+v) /
      ksB ((2*(n:ℂ)+v)/2) (↑(n-k))) =
    ∑ k ∈ range (n/2+1), ksN n (2*k) * 2^(2*n-2*k) * kzD k *
      kzH (2*(k:ℂ)+v) / ksB ((4*(k:ℂ)+v)/2) k := by
  have he := congrArg (momentFunc (jointCell 0 v 0)) (evenPoly n)
  simp only [map_sum,momentC,momentTable _ (jointStep okZero hv (jointOK hv))] at he
  have hy := congrArg (fun x : ℂ => 2^(2*n)*x) he
  rw [mul_sum,mul_sum] at hy
  apply Eq.trans _ (Eq.trans hy _)
  · refine sum_congr rfl ?_
    intro k hk
    rw [mem_range] at hk
    have ht := scaledCell hv (ksN (2*n) (2*k)) (n-k) k n 0 (by omega)
    rw [Nat.add_zero (2*n),pow_zero,mul_one,show 2*n-2*(n-k+k) = 0 by omega,pow_zero,mul_one,
      ← Nat.cast_add, Nat.sub_add_cancel (by omega : k ≤ n)] at ht
    exact ht.symm
  · refine sum_congr rfl ?_
    intro k hk
    rw [mem_range] at hk
    rw [scaledCell hv _ k k n (2*k) (by omega),
      show 2*n+2*k-2*(k+k)=2*n-2*k by omega, show 2*((k:ℂ)+k) = 4*k by ring]

theorem oddWeighted (n : ℕ) {v : ℂ} (hv : ksOk (1+v)) : kzOdd n v := by
  have he := congrArg (momentFunc (jointCell 0 (1+v) 0)) (oddPoly n)
  simp only [map_sum,momentC,momentTable _ (jointStep okZero hv (jointOK hv))] at he
  have hy := congrArg (fun x : ℂ => 2^(2*n)*x) he
  rw [mul_sum,mul_sum] at hy
  unfold kzOdd
  apply Eq.trans _ (Eq.trans hy _)
  · refine sum_congr rfl ?_
    intro k hk
    rw [mem_Icc] at hk
    have ht := scaledCell hv (ksN (2*n) (2*k-1)) (n-k+1) (k-1) n 0 (by omega)
    rw [Nat.add_zero (2*n),pow_zero,mul_one,show 2*n-2*(n-k+1+(k-1)) = 0 by omega,pow_zero,mul_one,
      ← Nat.cast_add, show n-k+1+(k-1) = n by omega,
      Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,
      show 2*((k:ℂ)-1)+(1+v) = 2*k-1+v by ring,show 2*(n:ℂ)+(1+v) = 2*n+v+1 by ring] at ht
    exact ht.symm
  · refine sum_congr rfl ?_
    intro k hk
    rw [mem_Icc] at hk
    rw [scaledCell hv _ k (k-1) n (2*k-1) (by omega),
      show 2*n+(2*k-1)-2*(k+(k-1)) = 2*n+1-2*k by omega,
      Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,
      show 2*((k:ℂ)-1)+(1+v) = 2*k-1+v by ring,
      show 2*((k:ℂ)+(k-1))+(1+v) = 4*k+v-1 by ring]

theorem prove_claim_32 : Audit.A3984.claim_32 := by
  intro n
  refine ⟨fun v hv => evenWeighted n hv, ?_, ?_, ?_⟩
  · intro v hv
    by_cases hn : n = 0
    · subst n
      simp [kzOdd]
    exact oddWeighted n (hv hn)
  · apply Eq.trans _ (Eq.trans (evenWeighted n okZero) _)
    · refine sum_congr rfl ?_
      intro k hk
      have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
      have hh : kzH (2*(k:ℂ)) = kzD k := centralNat _
      rw [add_zero,add_zero,hh,show 2*(n:ℂ)/2=n by ring,
        binNat (Nat.sub_le n k),show ksN n (n-k) = ksN n k by unfold ksN; rw [Nat.choose_symm hkn]]
    · refine sum_congr rfl ?_
      intro k _
      have hh : kzH (2*(k:ℂ)) = kzD k := centralNat _
      rw [add_zero,add_zero,hh,show 4*(k:ℂ)/2=2*k by ring,
        show 2*(k:ℂ) = ((2*k:ℕ):ℂ) by push_cast; rfl,binNat (by omega : k ≤ 2*k)]
      have hn : ksN (2*k) k ≠ 0 := by
        unfold ksN
        exact_mod_cast (Nat.choose_pos (by omega : k ≤ 2*k)).ne'
      unfold kzD
      field_simp
  · apply oddWeighted
    intro j h
    have hh := congrArg Complex.re h
    simp at hh
    linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem reflectIdentity {I J : Finset ℕ} {f g : ℕ → ℂ} {p q : ℕ → ℕ}
    (h : kpolyId I J f g p q) :
    kpolyId J I (fun k => (-1)^q k*g k) (fun k => (-1)^p k*f k) q p := by
  intro t
  have he := (h (-1*(1+t))).symm
  rw [show (1:ℂ) + -1*(1+t) = -1*t by ring] at he
  apply Eq.trans _ (Eq.trans he _)
  · exact sum_congr rfl fun k _ => by rw [mul_pow]; ring
  · exact sum_congr rfl fun k _ => by rw [mul_pow]; ring

theorem reverseIdentity {I J : Finset ℕ} {f g : ℕ → ℂ} {p q : ℕ → ℕ}
    (h : kpolyId I J f g p q) (D : ℕ) (hp : ∀ k ∈ I, p k ≤ D) (hq : ∀ k ∈ J, q k ≤ D) :
    (∑ k ∈ I, C (f k) * X^(D-p k)) =
    ∑ k ∈ J, C (g k) * ((1-X)^(q k) * X^(D-q k)) := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℂ))
  apply Polynomial.funext
  intro x
  rw [eval_mul,eval_mul,eval_X]
  by_cases hx : x = 0
  · rw [hx, zero_mul,zero_mul]
  apply congrArg (x * ·)
  have he := h ((1-x)/x)
  rw [show 1+(1-x)/x = 1/x by field_simp; ring] at he
  have ht := congrArg (fun z : ℂ => x^D*z) he
  rw [mul_sum,mul_sum] at ht
  simp only [eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X,eval_sub,eval_one]
  apply Eq.trans _ (Eq.trans ht _)
  · exact sum_congr rfl fun k hk => by rw [pow_sub₀ _ hx (hp k hk),div_pow,one_pow]; ring
  · exact sum_congr rfl fun k hk => by rw [pow_sub₀ _ hx (hq k hk),div_pow]; ring

theorem reOk {x : ℂ} (h : -1 < x.re) : ksOk x := by
  intro k hk
  have he := congrArg Complex.re hk
  simp only [Complex.neg_re,Complex.add_re,Complex.one_re,Complex.natCast_re] at he
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem jointFlip (u v : ℂ) (i j : ℕ) : jointCell u v i j = jointCell v u j i := by
  rw [jointCell,jointCell,add_comm u,add_comm i,mul_comm]

noncomputable def revA (u v : ℂ) (k : ℕ) :=
  (2:ℂ)^(2*k) * kpolyH (2*(u-k)+v) / ksB (u-k+v) (v/2)

noncomputable def revB (u v : ℂ) (k : ℕ) :=
  kpolyH (2*(u-k)+v) * kpolyH (2*(k:ℂ)+v) / ksB (u+v) ((2*(k:ℂ)+v)/2)

theorem reverseWeights {u v : ℂ} {D : ℕ}
    (hv : ksOk v) (hw : ksOk (2*(u-D)+v)) (h : ksOk ((2*(u-D)+v+v)/2))
    {k : ℕ} (hk : k ≤ D) :
    2^(2*D)*jointCell v (2*(u-D)+v) 0 (D-k) = kpolyH v * revA u v k ∧
    2^(2*D)*jointCell v (2*(u-D)+v) k (D-k) = revB u v k := by
  have he : 2*((D-k:ℕ):ℂ)+(2*(u-D)+v) = 2*(u-k)+v := by rw [Nat.cast_sub hk]; ring
  constructor
  · rw [jointFlip,jointFormula hw hv h,he, Nat.cast_zero, add_zero, Nat.add_zero, mul_zero,
      zero_add, he, show (2*(u-(k:ℂ))+v+v)/2 = u-k+v by ring,revA]
    have hp : (2:ℂ)^(2*D) = 2^(2*(D-k))*2^(2*k) := by
      rw [← pow_add, show 2*(D-k)+2*k=2*D by omega]
    rw [hp]
    change _ * (kpolyH _ * kpolyH _ / _ / _) = _
    field_simp
  · rw [jointFlip,jointFormula hw hv h,he, Nat.sub_add_cancel hk,
      ← Nat.cast_add, Nat.sub_add_cancel hk,
      show (2*(D:ℂ)+(2*(u-D)+v)+v)/2 = u+v by ring,revB]
    change _ * (kpolyH _ * kpolyH _ / _ / _) = _
    field_simp

-- Reverse both degree ranges about the largest exponent that occurs.
theorem reverseSum {I J : Finset ℕ} {f g : ℕ → ℂ} {p q : ℕ → ℕ}
    (h : kpolyId I J f g p q) {u v : ℂ} (hv : -1 < v.re)
    (h₁ : ∀ j, -1 < (2*(u-p j)+v).re) (h₂ : ∀ j, -1 < (2*(u-q j)+v).re) :
    (∑ k ∈ I, f k * revA u v (p k)) =
      (kpolyH v)⁻¹ * (∑ k ∈ J, g k * revB u v (q k)) := by
  let S := insert (p 0) (I.image p ∪ J.image q)
  have hS : S.Nonempty := ⟨p 0, mem_insert_self _ _⟩
  let D := S.max' hS
  have hp (k) (hk : k ∈ I) : p k ≤ D := by
    exact le_max' S _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem p hk)))
  have hq (k) (hk : k ∈ J) : q k ≤ D := by
    exact le_max' S _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem q hk)))
  have hw : -1 < (2*(u-D)+v).re := by
    have hd : D ∈ S := max'_mem S hS
    rcases mem_insert.mp hd with hd|hd
    · rw [hd]; exact h₁ _
    rcases mem_union.mp hd with hd|hd
    · obtain ⟨k,_,he⟩ := mem_image.mp hd
      rw [← he]; exact h₁ _
    · obtain ⟨k,_,he⟩ := mem_image.mp hd
      rw [← he]; exact h₂ _
  have ha := reOk hv
  have hb := reOk hw
  have hc : ksOk ((2*(u-D)+v+v)/2) := by
    apply reOk
    rw [Complex.div_ofNat_re,Complex.add_re]
    linarith
  have hc' : ksOk ((v+(2*(u-D)+v))/2) := by rwa [add_comm v]
  have hn : kpolyH v ≠ 0 := by
    have h₀ := capNe ha 0
    have h' := capNe (okHalf ha) 0
    simp only [cap,Nat.cast_zero,zero_add] at h₀ h'
    rw [kpolyH,ksB,show v-v/2+1 = v/2+1 by ring]
    exact div_ne_zero h₀ (mul_ne_zero h' h')
  have he := congrArg (momentFunc (jointCell v (2*(u-D)+v) 0))
    (reverseIdentity h D hp hq)
  simp only [map_sum,momentC,momentX,momentTable _ (jointStep ha hb hc')] at he
  have ht := congrArg (fun z : ℂ => 2^(2*D)*z) he
  rw [mul_sum,mul_sum] at ht
  have hrev : kpolyH v * (∑ k ∈ I, f k * revA u v (p k)) =
      (∑ k ∈ J, g k * revB u v (q k)) := by
    rw [mul_sum]
    apply Eq.trans _ (Eq.trans ht _)
    · refine sum_congr rfl ?_
      intro k hk
      rw [mul_left_comm _ (f k),mul_left_comm _ (f k),← (reverseWeights ha hb hc (hp k hk)).1]
    · refine sum_congr rfl ?_
      intro k hk
      rw [mul_left_comm _ (g k),(reverseWeights ha hb hc (hq k hk)).2]
  rw [← hrev,inv_mul_cancel_left₀ hn]

theorem prove_claim_13 : Audit.A3984.claim_13 := by
  intro s n m r f g p q h u v hv hd
  exact ⟨reverseSum h hv (fun j => (hd j).1) (fun j => (hd j).2.1),
    reverseSum (reflectIdentity h) hv (fun j => (hd j).2.1) (fun j => (hd j).1)⟩

theorem filteredMoments {I J : Finset ℕ} {f g : ℕ → ℂ} (h : kpolyId I J f g id id)
    {z : ℂ} (hz : ksOk z) :
    (∑ k ∈ I, f k * genA z k) = ∑ k ∈ J with k % 2 = 0, g k * genB z (k/2) := by
  have he : (∑ k ∈ I, C (f k) * (1+X)^k) = ∑ k ∈ J, C (g k) * X^k := by
    apply Polynomial.funext
    intro x
    simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X]
    exact h x
  have ht := congrArg (momentFunc (evenMom (genB z))) he
  simp only [map_sum,momentC,momentX,translateMoment (genPair hz)] at ht
  rw [ht,sum_filter]
  simp only [evenMom, Nat.dvd_iff_mod_eq_zero, mul_ite, mul_zero]

theorem shiftOK {v : ℂ} (hv : ksOk v) (i : ℕ) : ksOk ((i:ℂ)+v) := by
  intro j hj
  apply hv (i+j)
  push_cast
  linear_combination hj

theorem capAway {v : ℂ} {k : ℕ} (h : ksOk ((k:ℂ)+v)) : cap v k ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro j hj
  apply h j
  linear_combination hj

theorem genAW {v : ℂ} {k : ℕ} (h : ksOk ((k:ℂ)+v)) (hv : ksOk (v/2)) :
    genA v k = kpolyW v k := by
  have hn := capNe hv k
  have hd : ksB ((k:ℂ)+v) (v/2) = cap v k / (cap (v/2) 0 * cap (v/2) k) := by
    unfold ksB cap
    rw [Nat.cast_zero,zero_add,show (k:ℂ)+v-v/2+1 = k+v/2+1 by ring]
  have h' := capAway h
  rw [genA,kpolyW,kpolyH,centralCap,hd,← div_div _ ((2:ℂ)^k),div_div_eq_mul_div]
  field_simp

theorem genBU (v : ℂ) {k : ℕ} (h : k % 2 = 0) :
    genB v (k/2) = kpolyU v k := by
  rw [genBeq,kpolyU,← div_div,show 2*(k/2) = k by omega,
    show 2*((k/2:ℕ):ℂ) = k by
      rw [← Nat.cast_ofNat (R:=ℂ) (n:=2),← Nat.cast_mul,show 2*(k/2) = k by omega]]

theorem capCont {v : ℂ} {k : ℕ} (h : ksOk ((k:ℂ)+v)) :
    ContinuousAt (fun z => cap z k) v := by
  have hc : ContinuousAt (fun z => (k:ℂ)+z+1) v := by fun_prop
  refine (Complex.continuousAt_Gamma _ ?_).comp hc
  intro j hj
  apply h j
  linear_combination hj

theorem halfCont {v : ℂ} (hv : ksOk (v/2)) (k : ℕ) :
    ContinuousAt (fun z => cap (z/2) k) v := by
  have hh : ContinuousAt (fun z : ℂ => z/2) v := by fun_prop
  exact (capCont (shiftOK hv k)).comp (f:=fun z : ℂ => z/2) (x:=v) hh

theorem genACont {v : ℂ} {k : ℕ} (h : ksOk ((k:ℂ)+v)) (hv : ksOk (v/2)) :
    ContinuousAt (fun z => genA z k) v := by
  have hk : ksOk (((2*k:ℕ):ℂ)+v) := by
    rw [two_mul,Nat.cast_add,add_assoc]
    exact shiftOK h k
  exact ((capCont hk).mul (halfCont hv 0)).div₀
    (((halfCont hv k).mul (capCont h)).mul continuousAt_const)
    (mul_ne_zero (mul_ne_zero (capNe hv k) (capAway h)) (pow_ne_zero _ (by norm_num)))

theorem genBCont {v : ℂ} (hv : ksOk (v/2)) (k : ℕ) :
    ContinuousAt (fun z => genB z k) v :=
  ((continuousAt_const.mul (halfCont hv 0)).mul continuousAt_const).div₀
    ((halfCont hv k).mul continuousAt_const)
    (mul_ne_zero (capNe hv k) (pow_ne_zero _ (by norm_num)))

open Filter Topology

-- Approach the real parameter vertically, so no Gamma pole is crossed.
-- Only the Gamma factors on the two given finite supports need be regular
-- at the limiting point.
theorem supportMoments {I J : Finset ℕ} {f g : ℕ → ℂ} (h : kpolyId I J f g id id)
    {v : ℝ} (hv : ∀ k ∈ I ∪ J, ksOk ((k:ℂ)+v) ∧ ksOk ((v:ℂ)/2)) :
    (∑ k ∈ I, f k * kpolyW v k) = ∑ k ∈ J with k % 2 = 0, g k * kpolyU v k := by
  let z : ℝ → ℂ := fun t => v + t*Complex.I
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (v:ℂ)) := by
    have hz' : ContinuousAt z 0 := by unfold z; fun_prop
    simpa [z] using hz'.continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
  have hL : Tendsto (fun t => ∑ k ∈ I, f k * genA (z t) k) (𝓝[>] 0)
      (𝓝 (∑ k ∈ I, f k * kpolyW v k)) := by
    apply tendsto_finsetSum
    intro k hk
    obtain ⟨h₁,h₂⟩ := hv k (mem_union_left _ hk)
    rw [← genAW h₁ h₂]
    exact ((genACont h₁ h₂).tendsto.comp hz).const_mul _
  have hR : Tendsto (fun t => ∑ k ∈ J with k % 2 = 0, g k * genB (z t) (k/2)) (𝓝[>] 0)
      (𝓝 (∑ k ∈ J with k % 2 = 0, g k * kpolyU v k)) := by
    apply tendsto_finsetSum
    intro k hk
    obtain ⟨hk,he⟩ := mem_filter.mp hk
    have hh := (hv k (mem_union_right _ hk)).2
    rw [← genBU _ he]
    exact ((genBCont hh (k/2)).tendsto.comp hz).const_mul _
  apply tendsto_nhds_unique_of_eventuallyEq hL hR
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply filteredMoments h
  intro j hj
  have hi := congrArg Complex.im hj
  simp [z] at hi
  exact (Set.mem_Ioi.mp ht).ne' hi

theorem prove_claim_17 : Audit.A3984.claim_17 := by
  intro s n m r f g v I J h hv
  refine ⟨supportMoments h hv, ?_⟩
  have hm := supportMoments (reflectIdentity h) (v:=v) (by rwa [union_comm])
  simp only [id] at hm
  apply Eq.trans hm
  refine sum_congr rfl ?_
  intro k hk
  have he : 2 ∣ k := Nat.dvd_of_mod_eq_zero (mem_filter.mp hk).2
  rw [(even_iff_two_dvd.mpr he).neg_one_pow,one_mul]

open MeasureTheory

-- The derivative of sin²(x/2) absorbs the two shifts by 1 in the beta integral.
theorem squareShift {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (r:ℂ) * (((r^2:ℝ):ℂ)^((z+1)/2-1)) = (r:ℂ)^z := by
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [sq,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hr.le hr.le,
    ← Complex.cpow_add _ _ hn]
  conv_lhs => lhs; rw [← Complex.cpow_one (r:ℂ)]
  rw [← Complex.cpow_add _ _ hn,show 1+((z+1)/2-1+((z+1)/2-1)) = z by ring]

theorem halfTrig {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    0 < Real.sin (x/2) ∧ 0 < Real.cos (x/2) := by
  constructor
  · apply Real.sin_pos_of_mem_Ioo
    exact ⟨by linarith [hx.1], by linarith [hx.1,hx.2]⟩
  · apply Real.cos_pos_of_mem_Ioo
    exact ⟨by linarith [hx.1,hx.2],by linarith [hx.2]⟩

theorem betaAtTrig {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) (u v : ℂ) :
    (Real.sin (x/2)*Real.cos (x/2)) •
        ((((Real.sin (x/2)^2:ℝ):ℂ)^((v+1)/2-1)) *
          (1-((Real.sin (x/2)^2:ℝ):ℂ))^((u+1)/2-1)) =
      (Real.cos (x/2) : ℂ)^u * (Real.sin (x/2) : ℂ)^v := by
  obtain ⟨hs,hc⟩ := halfTrig hx
  have ht : 1 - ((Real.sin (x/2)^2:ℝ):ℂ) = ((Real.cos (x/2)^2:ℝ):ℂ) := by
    exact_mod_cast (show 1 - Real.sin (x/2)^2 = Real.cos (x/2)^2 by linarith [Real.sin_sq_add_cos_sq (x/2)])
  rw [ht,Complex.real_smul,Complex.ofReal_mul,mul_mul_mul_comm,squareShift hs,squareShift hc,mul_comm]

theorem halfRe {z : ℂ} (h : -1 < z.re) : 0 < ((z+1)/2).re := by
  rw [Complex.div_ofNat_re,Complex.add_re,Complex.one_re]
  linarith

theorem integralBeta {u v : ℂ} (hu : -1 < u.re) (hv : -1 < v.re) :
    ksI u v = Complex.betaIntegral ((v+1)/2) ((u+1)/2) ∧
    IntervalIntegrable (fun x => (Real.cos (x/2):ℂ)^u * (Real.sin (x/2):ℂ)^v)
      volume 0 Real.pi := by
  let F (x : ℝ) := Real.sin (x/2)^2
  let D (x : ℝ) := Real.sin (x/2)*Real.cos (x/2)
  let B (t : ℝ) := (t:ℂ)^((v+1)/2-1) * (1-(t:ℂ))^((u+1)/2-1)
  have hc : ContinuousOn F (Set.uIcc 0 Real.pi) := by
    have h : Continuous (fun x : ℝ => Real.sin (x/2) ^ 2) :=
      (Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2
    exact h.continuousOn
  have hd (x) (_ : x ∈ Set.Ioo (min 0 Real.pi) (max 0 Real.pi)) : HasDerivAt F (D x) x := by
    unfold F D
    have hd := ((hasDerivAt_id' x).div_const 2).sin.pow 2
    rw [show Real.sin (x/2)*Real.cos (x/2) = ((2:ℕ):ℝ) * Real.sin (x/2)^(2-1:ℕ) *
        (Real.cos (x/2)*(1/2)) by norm_num; ring]
    exact hd
  have hn (x) (hx : x ∈ Set.Ioo (min 0 Real.pi) (max 0 Real.pi)) : 0 ≤ D x := by
    rw [min_eq_left Real.pi_pos.le,max_eq_right Real.pi_pos.le] at hx
    exact mul_nonneg (halfTrig hx).1.le (halfTrig hx).2.le
  have h₀ : F 0 = 0 := by simp [F]
  have hπ : F Real.pi = 1 := by simp [F,Real.sin_pi_div_two]
  have he : (fun x => D x • (B ∘ F) x) =ᵐ[volume.restrict (Set.uIoc 0 Real.pi)]
      (fun x => (Real.cos (x/2):ℂ)^u * (Real.sin (x/2):ℂ)^v) := by
    rw [Set.uIoc_of_le Real.pi_pos.le,← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact betaAtTrig hx u v
  constructor
  · have hi := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g:=B) hc hd hn
    rw [h₀,hπ] at hi
    exact (intervalIntegral.integral_congr_ae_restrict he).symm.trans hi
  · have hb : IntervalIntegrable B volume (F 0) (F Real.pi) := by
      rw [h₀,hπ]
      exact Complex.betaIntegral_convergent (halfRe hv) (halfRe hu)
    exact ((intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg hc hd hn).mpr hb).congr_ae he

theorem centralDen {z : ℂ} (h : -1 < z.re) : Complex.Gamma (z/2+1) ≠ 0 := by
  apply Complex.Gamma_ne_zero_of_re_pos
  rw [Complex.add_re,Complex.div_ofNat_re,Complex.one_re]
  linarith

theorem betaDouble {z : ℂ} (h : -1 < z.re) :
    Complex.Gamma ((z+1)/2) = Complex.Gamma (z+1) * 2^(-z) *
      (Real.sqrt Real.pi:ℂ) / Complex.Gamma (z/2+1) := by
  rw [eq_div_iff (centralDen h)]
  have he := Complex.Gamma_mul_Gamma_add_half ((z+1)/2)
  rw [show (z+1)/2+1/2 = z/2+1 by ring,show 2*((z+1)/2)=z+1 by ring,
    show 1-(z+1) = -z by ring] at he
  exact he

theorem betaFormula {u v : ℂ} (hu : -1 < u.re) (hv : -1 < v.re) :
    ksI u v = ksM u v := by
  rw [(integralBeta hu hv).1,Complex.betaIntegral_eq_Gamma_mul_div _ _ (halfRe hv) (halfRe hu),
    betaDouble hu,betaDouble hv, show (v+1)/2+(u+1)/2 = (u+v)/2+1 by ring]
  have hs : (Real.sqrt Real.pi:ℂ)^2 = (Real.pi:ℂ) := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have ha := centralDen hu
  have hb := centralDen hv
  have hc : Complex.Gamma ((u+v)/2+1) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    rw [Complex.add_re,Complex.div_ofNat_re,Complex.add_re,Complex.one_re]
    linarith
  unfold ksM ksB
  rw [show u-u/2+1 = u/2+1 by ring,show v-v/2+1 = v/2+1 by ring,
    show (u+v)/2-u/2+1 = v/2+1 by ring,show -u-v = -u+ -v by ring,
    Complex.cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0),div_div_eq_mul_div]
  field_simp
  ring_nf
  rw [hs]
  ac_rfl

theorem betaSymm {u v : ℂ} (hu : -1 < u.re) (hv : -1 < v.re) : ksI v u = ksI u v := by
  rw [(integralBeta hu hv).1,(integralBeta hv hu).1,Complex.betaIntegral_symm]

theorem zeroFormula {u : ℂ} (hu : -1 < u.re) :
    ksI u 0 = (2:ℂ)^(-u) * Real.pi * ksB u (u/2) := by
  rw [betaFormula hu (by norm_num),ksM,sub_zero,add_zero,zero_div]
  have hz : ksB 0 0 = 1 := by norm_num [ksB]
  have h' : ksB (u/2) (u/2) = 1 := by
    rw [ksB,sub_self,zero_add,Complex.Gamma_one,mul_one,div_self (centralDen hu)]
  rw [hz,h',mul_one,div_one]

theorem integralJ (m : ℕ) {v : ℂ} (hv : -1 < v.re) :
    ksJ m v = if 2 ∣ m then ksI m v else 0 := by
  let F (x : ℝ) := (Real.cos x:ℂ)^m * (Real.sin x:ℂ)^v
  have hm : -1 < (m:ℂ).re := by
    rw [Complex.natCast_re]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have h₁ : IntervalIntegrable F volume 0 (Real.pi/2) := by
    have hi := (integralBeta hm hv).2.comp_mul_left (c:=2)
    simpa only [F,zero_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Complex.cpow_natCast] using hi
  have hs (x : ℝ) : F (Real.pi-x) = (-1:ℂ)^m * F x := by
    unfold F
    rw [Real.cos_pi_sub,Real.sin_pi_sub,Complex.ofReal_neg,neg_eq_neg_one_mul,mul_pow,mul_assoc]
  have ht (x : ℝ) : (-1:ℂ)^m * F (Real.pi-x) = F x := by
    rw [← hs,sub_sub_cancel]
  have h₂ : IntervalIntegrable F volume (Real.pi/2) Real.pi := by
    have h' := ((h₁.const_mul ((-1:ℂ)^m)).comp_sub_left Real.pi).symm
    simpa only [ht,show Real.pi-Real.pi/2 = Real.pi/2 by ring,sub_zero] using h'
  have he := intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi/2) F Real.pi
  simp only [hs,show Real.pi-Real.pi/2 = Real.pi/2 by ring,sub_zero,
    intervalIntegral.integral_const_mul] at he
  have hI : ksI m v = 2 * ∫ x in (0:ℝ)..Real.pi/2, F x := by
    have h' := intervalIntegral.integral_comp_div (a:=0) (b:=Real.pi) F (by norm_num : (2:ℝ) ≠ 0)
    rw [zero_div,Complex.real_smul,Complex.ofReal_ofNat] at h'
    simpa only [ksI,F,Complex.cpow_natCast] using h'
  change (∫ x in (0:ℝ)..Real.pi, F x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,← he,hI]
  split_ifs with h
  · rw [(even_iff_two_dvd.mpr h).neg_one_pow]
    ring
  · have ho : Odd m := by rw [Nat.odd_iff]; omega
    rw [ho.neg_one_pow]
    ring

theorem prove_claim_1 : Audit.A3984.claim_1 := by
  intro u v m hu hv
  have hz : -1 < (0:ℂ).re := by norm_num
  have hm : -1 < (m:ℂ).re := by
    rw [Complex.natCast_re]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  refine ⟨zeroFormula hu,betaSymm hz hu,?_,betaFormula hu hv,?_,betaSymm hu hv⟩
  · rw [integralJ m hz]
    split_ifs with h
    · obtain ⟨k,rfl⟩ := h
      rw [zeroFormula hm,Complex.cpow_neg,Complex.cpow_natCast,zpow_neg,zpow_natCast,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      rw [show ((2*k:ℕ):ℂ) = 2*k by push_cast; rfl,centralNat]
    · rfl
  · rw [integralJ m hv,betaFormula hm hv]

end Sub.S7997
