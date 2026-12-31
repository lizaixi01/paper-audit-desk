import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11353

open Finset

-- Gaussian binomial in polynomial Pascal form. The factorial identity is proved below.
def apChoose {R : Type} [CommRing R] (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => apChoose q n k + q^(k+1) * apChoose q n (k+1)

def apNum {R : Type} [CommRing R] (q : R) (n : ℕ) : R :=
  ∑ i ∈ range n, q^i

def apProd {R : Type} [CommRing R] (q : R) (a b c d k : ℕ) : R :=
  apChoose q a k * apChoose q c k *
    apChoose q (a+b-k) a * apChoose q (c+d-k) c

def apLimit (a b c d : ℕ) : ℕ := min (min a b) (min c d)

noncomputable def apC (R : Type) [CommRing R] [Algebra ℚ R] (m : ℕ) : R :=
  algebraMap ℚ R (((m:ℚ)^2-1)/24)

variable {R : Type} [CommRing R] {m : ℕ} {q : R}

def apD (x : R) (n : ℕ) : R := x^n - 1

def apP (x : R) (n : ℕ) : R := ∏ j ∈ Ico 1 n, (1 - x^j)

def apE (x : R) (n t : ℕ) : R :=
  apNum (x^n) (t+1) * ∏ j ∈ Ico 1 n, (1 - x^j * (x^n)^t)

noncomputable def apB (x : R) : R := x * Ring.inverse (1-x)
noncomputable def apH (x : R) : R := x * (Ring.inverse (1-x))^2

structure ApCtx (x : R) (n : ℕ) : Prop where
  pos : 0 < n
  cube : (apD x n)^3 = 0
  unit : ∀ j : ℕ, 0 < j → j < n → IsUnit (1 - x^j)

abbrev ApPoly := MvPolynomial (Fin 5) ℤ

noncomputable def apEval (α : ApPoly) (a b c d k : ℤ) : ℤ :=
  MvPolynomial.eval ![a,b,c,d,k] α

def ApGood (α : ApPoly) : Prop :=
  (∀ r a b c d k : ℤ, apEval α (r*a) (r*b) (r*c) (r*d) (r*k) =
    r^2 * apEval α a b c d k) ∧ (∀ k : ℤ, apEval α 0 0 0 0 k = k^2)

noncomputable def apW (u : Rˣ) (α : ApPoly) (a b c d k : ℕ) : R :=
  ((u ^ (apEval α a b c d k) : Rˣ) : R) * apProd (u:R) a b c d k

-- The support in (23) is 0 ≤ k ≤ min(a,b,c,d).
noncomputable def apA (u : Rˣ) (α : ApPoly) (a b c d : ℕ) : R :=
  ∑ k ∈ range (apLimit a b c d + 1), apW u α a b c d k

def apOrd (a b c d : ℕ) : ℕ :=
  ∑ k ∈ range (apLimit a b c d + 1),
    a.choose k * c.choose k * (a+b-k).choose a * (c+d-k).choose c

abbrev ApL := LaurentPolynomial ℚ

noncomputable def apX : ApLˣ :=
  (LaurentPolynomial.isUnit_T (R := ℚ) 1).unit

def claim_1 : Prop :=
  ∀ α : ApPoly, ApGood α → ∀ m : ℕ, 0 < m → ∀ a b c d : ℕ,
    apA (1 : ApLˣ) α a b c d = (apOrd a b c d : ApL) ∧
    (Polynomial.toLaurent (Polynomial.cyclotomic m ℚ))^3 ∣
      apA apX α (m*a) (m*b) (m*c) (m*d) - apA (apX^(m^2)) α a b c d
       + apC ApL m * ((apX : ApL)^m - 1)^2 * ((a:ApL)*b + (c:ApL)*d) *
          apA (1 : ApLˣ) α a b c d

theorem apPascalOutside (x : R) {n k : ℕ} (h : n < k) : apChoose x n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rw [apChoose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [apChoose, ih (k := k) (by omega), ih (k := k+1) (by omega), mul_zero, add_zero]

theorem apPascalSplit (x : R) (a b : ℕ) :
    apNum x (a+b) = apNum x a + x^a * apNum x b := by
  unfold apNum
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, sum_range_succ, ih, sum_range_succ (n := b), pow_add]
    ring

theorem apPascalTopOfRec (x : R) {n : ℕ}
    (ih : ∀ {j : ℕ}, j ≤ n → apNum x (j+1) * apChoose x n (j+1) =
      apNum x (n-j) * apChoose x n j)
    {k : ℕ} (h : k ≤ n) :
    apNum x (n+1-k) * apChoose x (n+1) k = apNum x (n+1) * apChoose x n k := by
  cases k with
  | zero => simp [apChoose]
  | succ k =>
    have hs := apPascalSplit x (k+1) (n-k)
    rw [show k+1+(n-k) = n+1 by omega] at hs
    rw [Nat.succ_sub_succ, apChoose, mul_add, ← ih (j := k) (by omega), hs]
    ring

theorem apRec (x : R) {n k : ℕ} (h : k ≤ n) :
    apNum x (k+1) * apChoose x n (k+1) = apNum x (n-k) * apChoose x n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp [apChoose, apNum]
  | succ n ih =>
    by_cases hk : k ≤ n
    · have hs := apPascalSplit x (k+1) (n-k)
      rw [show k+1+(n-k) = n+1 by omega] at hs
      rw [apPascalTopOfRec x ih hk, apChoose, hs, mul_add,
        mul_left_comm (apNum x (k+1)) (x^(k+1)), ih hk]
      ring
    · rw [apPascalOutside x (by omega), show n+1-k = 0 by omega]
      simp [apNum]

theorem apTop (x : R) {n k : ℕ} (h : k ≤ n) :
    apNum x (n+1-k) * apChoose x (n+1) k = apNum x (n+1) * apChoose x n k :=
  apPascalTopOfRec x (apRec x) h

theorem apOne (n k : ℕ) : apChoose (1:R) n k = (n.choose k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp [apChoose, Nat.choose]
  | succ n ih =>
    cases k with
    | zero => simp [apChoose]
    | succ k => rw [apChoose, ih, ih, Nat.choose_succ_succ, Nat.cast_add, one_pow, one_mul]

theorem apMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (n k : ℕ) :
    f (apChoose x n k) = apChoose (f x) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [apChoose]
  | succ n ih =>
    cases k with
    | zero => simp [apChoose]
    | succ k => simp only [apChoose, map_add, map_mul, map_pow, ih]

theorem apTel (x : R) (n : ℕ) : (1-x) * apNum x n = 1-x^n := by
  unfold apNum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

def apPascalFact (x : R) (n : ℕ) : R := ∏ j ∈ range n, apNum x (j+1)

theorem apFactorial (x : R) {n k : ℕ} (h : k ≤ n) :
    apChoose x n k * apPascalFact x k * apPascalFact x (n-k) = apPascalFact x n := by
  have step (a : ℕ) : apPascalFact x (a+1) = apPascalFact x a * apNum x (a+1) := by
    unfold apPascalFact
    rw [prod_range_succ]
  induction k with
  | zero => simp [apChoose, apPascalFact]
  | succ k ih =>
    have hk : k ≤ n := by omega
    have ht : apPascalFact x (n-(k+1)) * apNum x (n-k) = apPascalFact x (n-k) := by
      have hs := step (n-(k+1))
      rw [show n-(k+1)+1 = n-k by omega] at hs
      exact hs.symm
    rw [step]
    calc
      _ = (apNum x (k+1) * apChoose x n (k+1)) * apPascalFact x k *
          apPascalFact x (n-(k+1)) := by ring
      _ = apChoose x n k * apPascalFact x k *
          (apPascalFact x (n-(k+1)) * apNum x (n-k)) := by rw [apRec x hk]; ring
      _ = apPascalFact x n := by rw [ht, ih hk]

theorem apUnitN [Algebra ℚ R] (n : ℕ) (hn : 0 < n) : IsUnit (n:R) := by
  have hrat : IsUnit (n:ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')
  simpa only [map_natCast] using hrat.map (algebraMap ℚ R)

theorem apCeq [Algebra ℚ R] (m : ℕ) : 24 * apC R m = (m:R)^2-1 := by
  have he : 24 * (((m:ℚ)^2 - 1)/24) = (m:ℚ)^2-1 := by ring
  simpa only [apC, map_mul, map_ofNat, map_sub, map_pow, map_natCast, map_one] using
    congrArg (algebraMap ℚ R) he

theorem apLiftUnit {q : R} {m : ℕ} (h : ApCtx q m) {u v : R} (hu : IsUnit u)
    (hd : apD q m ∣ v-u) : IsUnit v := by
  obtain ⟨w, hw⟩ := hd
  have hz : IsNilpotent (v-u) := ⟨3, by rw [hw, mul_pow, h.cube, zero_mul]⟩
  simpa only [add_sub_cancel] using hz.isUnit_add_left_of_commute hu (Commute.all _ _)

theorem apPowDiv (x : R) (m t : ℕ) : apD x m ∣ (x^m)^t - 1 := by
  refine ⟨apNum (x^m) t, ?_⟩
  unfold apD
  linear_combination apTel (x^m) t

theorem apShift {q : R} {m : ℕ} (h : ApCtx q m) (t : ℕ) :
    apD q m ^ 2 * (q^m)^t = apD q m ^ 2 := by
  obtain ⟨y,e⟩ := apPowDiv q m t
  linear_combination apD q m ^ 2 * e + y * h.cube

theorem apUshift {q : R} {m : ℕ} (h : ApCtx q m) (j t : ℕ)
    (h1 : 0 < j) (h2 : j < m) : IsUnit (1-q^j*(q^m)^t) := by
  apply apLiftUnit h (h.unit j h1 h2)
  obtain ⟨y,e⟩ := apPowDiv q m t
  refine ⟨-q^j * y, ?_⟩
  linear_combination -q^j * e

theorem apUnitC {q : R} {m : ℕ} (h : ApCtx q m) (z : R) :
    IsUnit (1-z*apD q m^2) := by
  apply apLiftUnit h isUnit_one
  exact ⟨-z * apD q m, by ring⟩

theorem apNumDiv (q : R) (m a n : ℕ) :
    apD q m ∣ apNum ((q^m)^a) n - (n:R) := by
  induction n with
  | zero => simp [apNum]
  | succ n ih =>
    have e : apNum ((q^m)^a) (n+1) = apNum ((q^m)^a) n + ((q^m)^a)^n :=
      sum_range_succ _ _
    rw [e, Nat.cast_succ, ← pow_mul (q^m) a n, add_sub_add_comm]
    exact dvd_add ih (apPowDiv q m (a*n))

theorem apUnitNum [Algebra ℚ R] {q : R} {m : ℕ} (h : ApCtx q m) (a n : ℕ) (hn : 0 < n) :
    IsUnit (apNum ((q^m)^a) n) :=
  apLiftUnit h (apUnitN n hn) (apNumDiv q m a n)

theorem apDropNum {q : R} {m : ℕ} (h : ApCtx q m) (a n : ℕ) :
    apD q m ^ 2 * apNum ((q^m)^a) n = apD q m ^ 2 * (n:R) := by
  obtain ⟨y,e⟩ := apNumDiv q m a n
  linear_combination apD q m ^ 2 * e + y * h.cube

theorem apDropG {q : R} {m : ℕ} (h : ApCtx q m) (a n k : ℕ) :
    apD q m ^ 2 * apChoose ((q^m)^a) n k = apD q m ^ 2 * (n.choose k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp [apChoose]
  | succ n ih =>
    cases k with
    | zero => simp [apChoose]
    | succ k =>
      rw [apChoose, Nat.choose_succ_succ, Nat.cast_add, mul_add, ih k,
        ← mul_assoc, ← pow_mul, apShift h, ih (k+1), mul_add]

variable {R : Type} [CommRing R] {q : R} {m : ℕ}

theorem apCross [Algebra ℚ R] (q : R) {m a b : ℕ} (hm : 0 < m) (hb : b < a) :
    apE q m b * apChoose q (m*a) (m*(b+1)) =
      apE q m (a-b-1) * apChoose q (m*a) (m*b) := by
  let x := (Polynomial.X : Polynomial ℚ)
  -- Each step adds the largest left index and the smallest right index.
  have crossProd {k n l s : ℕ} (hn : k + s + l = n) :
      (∏ j ∈ Ico (k+1) (k+s+1), (1-x^j)) * apChoose x n (k+s) =
      (∏ j ∈ Ico (l+1) (l+s+1), (1-x^j)) * apChoose x n k := by
    induction s generalizing l with
    | zero => simp
    | succ s ih =>
      have step := congrArg (fun y => (1-x)*y) (apRec x (n := n) (k := k+s) (by omega))
      rw [← mul_assoc, ← mul_assoc, apTel, apTel, show n-(k+s) = l+1 by omega] at step
      rw [show k+s.succ = k+s+1 by omega,
          prod_Ico_succ_top (show k+1 ≤ k+s+1 by omega),
          prod_eq_prod_Ico_succ_bot (show l+1 < l+s.succ+1 by omega),
          show l+s.succ+1 = l+1+s+1 by omega,
          mul_assoc, step, mul_left_comm, mul_assoc (1-x^(l+1)),
          ← ih (l := l+1) (by omega)]

  have factor (t : ℕ) :
      (∏ j ∈ Ico (m*t+1) (m*t+m+1), (1-x^j)) = (1-x^m)*apE x m t := by
    rw [show m*t+1 = 1+m*t by omega, show m*t+m+1 = m+1+m*t by omega,
        ← prod_Ico_add' (fun j => 1-x^j) 1 (m+1) (m*t),
        prod_Ico_succ_top hm, apE, ← mul_assoc, apTel, ← pow_mul,
        Nat.mul_succ, Nat.add_comm (m*t) m, mul_comm]
    simp only [pow_add, pow_mul]

  have hn : m*b + m + m*(a-b-1) = m*a := by
    rw [← Nat.mul_succ, ← Nat.mul_add, show b+1+(a-b-1) = a by omega]
  have h := crossProd (k := m*b) (s := m) (l := m*(a-b-1)) hn
  rw [factor, factor, ← Nat.mul_succ,
      mul_assoc, mul_assoc (1-x^m)] at h
  have hnz : 1-x^m ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hd := congrArg Polynomial.natDegree he
    rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow] at hd
    omega
  let f := Polynomial.eval₂RingHom (algebraMap ℚ R) q
  have hx : f x = q := Polynomial.eval₂_X _ _
  have he := congrArg f (mul_left_cancel₀ hnz h)
  simpa only [apE, apNum, map_mul, map_sum, map_prod, map_sub, map_one,
    map_pow, apMap, hx] using he

private theorem apSumB_pair (x y D : R) (hx : IsUnit (1-x)) (hy : IsUnit (1-y))
    (hxy : x*y = 1+D) (hc : D^3 = 0) :
    D * (1 + apB x + apB y) = D^2 * apH x := by
  have hb (z : R) (hz : IsUnit (1-z)) : (1-z) * apB z = z := by
    rw [apB, mul_left_comm, Ring.mul_inverse_cancel _ hz, mul_one]
  have hh : (1-x)^2 * apH x = x := by
    rw [apH, mul_left_comm, ← mul_pow, Ring.mul_inverse_cancel _ hx, one_pow, mul_one]
  apply ((hx.pow 2).mul hy).mul_left_cancel
  calc
    _ = D*(1-x)*((1-x)*(1-y) + ((1-x)*apB x)*(1-y) + ((1-y)*apB y)*(1-x)) := by ring
    _ = D^2*((1-x)^2 * apH x)*(1-y) := by
      rw [hb x hx, hb y hy, hh]
      linear_combination (D^2 - D*(1-x))*hxy + hc
    _ = _ := by ring

theorem apSumB {q : R} {m : ℕ} (h : ApCtx q m) :
    2 * apD q m * (∑ j ∈ Ico 1 m, apB (q^j)) =
      -((m:R)-1) * apD q m + apD q m ^ 2 * (∑ j ∈ Ico 1 m, apH (q^j)) := by
  have href : (∑ j ∈ Ico 1 m, apB (q^(m-j))) = ∑ j ∈ Ico 1 m, apB (q^j) := by
    simpa using sum_Ico_reflect (fun j => apB (q^j)) 1 (Nat.le_succ m)
  have hs : (∑ j ∈ Ico 1 m, apD q m * (1 + apB (q^j) + apB (q^(m-j)))) =
      ∑ j ∈ Ico 1 m, apD q m ^ 2 * apH (q^j) := by
    refine sum_congr rfl ?_
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
    apply apSumB_pair _ _ _ (h.unit j hj₁ hj₂) (h.unit (m-j) (by omega) (by omega)) _ h.cube
    rw [← pow_add, Nat.add_sub_of_le hj₂.le, apD]
    ring
  rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, href, sum_const,
    Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub h.pos, Nat.cast_one] at hs
  linear_combination hs

theorem apSumH {R : Type} [CommRing R] [Algebra ℚ R] {q : R} {m : ℕ} (h : ApCtx q m) :
    apD q m ^ 2 * (∑ j ∈ Ico 1 m, apH (q^j)) = -2 * apC R m * apD q m ^ 2 := by
  -- Work throughout with the factor D², so that only units are cancelled.
  let T (k : ℕ) : R := apD q m ^ 2 * ∑ j ∈ Ico 1 m, (q^j)^k * apH (q^j)
  have hGeom (j : ℕ) (hj : j ∈ Ico 1 m) :
      apD q m ^ 2 * apNum (q^j) m = 0 := by
    obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
    apply (h.unit j hj₁ hj₂).mul_left_cancel
    rw [mul_left_comm, apTel, ← pow_mul, Nat.mul_comm j m, pow_mul, mul_sub, mul_one,
      apShift h, sub_self, mul_zero]

  have hTotal :
      (∑ k ∈ range m, T k) = 0 := by
    unfold T
    rw [← mul_sum, sum_comm, mul_sum]
    apply sum_eq_zero
    intro j hj
    rw [← sum_mul, ← mul_assoc]
    change (apD q m ^ 2 * apNum (q^j) m) * apH (q^j) = 0
    rw [hGeom j hj, zero_mul]

  have hFirst :
      2 * T 1 - 2 * T 0 = ((m:R)-1) * apD q m ^ 2 := by
    have hd : T 1 - T 0 =
        -(apD q m ^ 2 * ∑ j ∈ Ico 1 m, apB (q^j)) := by
      unfold T
      rw [← mul_sub, ← mul_neg, ← sum_sub_distrib, ← sum_neg_distrib]
      apply congrArg (fun u : R => apD q m ^ 2 * u)
      refine sum_congr rfl ?_
      intro j hj
      obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
      have hu := Ring.mul_inverse_cancel _ (h.unit j hj₁ hj₂)
      rw [apH, apB, pow_one, pow_zero]
      linear_combination -q^j * Ring.inverse (1-q^j) * hu
    linear_combination 2 * hd - apD q m * apSumB h - (∑ j ∈ Ico 1 m, apH (q^j)) * h.cube

  have hStep (k : ℕ) (hk : k+1 < m) :
      T (k+2) - 2 * T (k+1) + T k = -(apD q m ^ 2) := by
    calc
      _ = apD q m ^ 2 * ∑ j ∈ Ico 1 m, (q^(k+1))^j := by
        unfold T
        rw [mul_left_comm (2:R) (apD q m ^ 2), ← mul_sub, ← mul_add, mul_sum _ _ (2:R),
          ← sum_sub_distrib, ← sum_add_distrib]
        apply congrArg (fun u : R => apD q m ^ 2 * u)
        refine sum_congr rfl ?_
        intro j hj
        obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
        have hu : (1-q^j)^2 * apH (q^j) = q^j := by
          rw [apH, mul_left_comm, ← mul_pow, Ring.mul_inverse_cancel _ (h.unit j hj₁ hj₂),
            one_pow, mul_one]
        rw [show (q^(k+1))^j = (q^j)^(k+1) by rw [← pow_mul, Nat.mul_comm, pow_mul],
          pow_succ (q^j) (k+1), pow_succ (q^j) k]
        linear_combination (q^j)^k * hu
      _ = _ := by
        have hg := hGeom (k+1) (mem_Ico.mpr ⟨Nat.succ_pos k, hk⟩)
        unfold apNum at hg
        rw [sum_range_eq_add_Ico _ h.pos, pow_zero, mul_add, mul_one] at hg
        linear_combination hg

  have hClosed (k : ℕ) (hk : k < m) :
      2 * T k = 2 * T 0 + (k:R) * ((m:R)-k) * apD q m ^ 2 := by
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one =>
      rw [Nat.cast_one]
      linear_combination hFirst
    | more k h₀ h₁ =>
      have hstep := hStep k (by omega)
      specialize h₀ (by omega)
      specialize h₁ (by omega)
      rw [Nat.cast_add, Nat.cast_ofNat]
      rw [Nat.cast_succ] at h₁
      linear_combination 2 * hstep + 2 * h₁ - h₀

  have hPartial (r : ℕ) (hr : r ≤ m) :
      12 * (∑ k ∈ range r, T k) =
        12 * (r:R) * T 0 + (r:R) * ((r:R)-1) * (3*(m:R)-2*r+1) * apD q m ^ 2 := by
    induction r with
    | zero => simp
    | succ r ih =>
      specialize ih (Nat.le_of_succ_le hr)
      rw [sum_range_succ, Nat.cast_succ]
      linear_combination ih + 6 * hClosed r hr

  have ht : T 0 = apD q m ^ 2 * (∑ j ∈ Ico 1 m, apH (q^j)) := by simp [T]
  have hu : IsUnit (12:R) := by simpa using apUnitN (R:=R) 12 (by decide)
  have hc : 24 * apC R m = (m:R)^2 - 1 := apCeq m
  have hs := hPartial m le_rfl
  rw [hTotal] at hs
  rw [← ht]
  apply (hu.mul (apUnitN (R:=R) m h.pos)).mul_left_cancel
  linear_combination -hs + (m:R) * apD q m ^ 2 * hc

theorem apProdExp {R : Type} [CommRing R] {q : R} {m : ℕ}
    (ctx : ApCtx q m) (z : R) (hz : z^3 = 0) :
    2 * (∏ j ∈ Ico 1 m, (1 - z * apB (q^j))) =
      2 - 2*z*(∑ j ∈ Ico 1 m, apB (q^j)) +
      z^2*((∑ j ∈ Ico 1 m, apB (q^j))^2 + (∑ j ∈ Ico 1 m, apB (q^j)) -
        (∑ j ∈ Ico 1 m, apH (q^j))) := by
  have step (b h B H : R) (hb : b^2 = h - b) :
      (1-z*b) * (2 - 2*z*B + z^2*(B^2+B-H)) =
        2 - 2*z*(b+B) + z^2*((b+B)^2 + (b+B) - (h+H)) := by
    linear_combination -(z^2) * hb - b * (B^2+B-H) * hz
  have expand (s : Finset ℕ) (hs : s ⊆ Ico 1 m) :
      2 * (∏ j ∈ s, (1 - z * apB (q^j))) =
        2 - 2*z*(∑ j ∈ s, apB (q^j)) +
        z^2*((∑ j ∈ s, apB (q^j))^2 + (∑ j ∈ s, apB (q^j)) -
          (∑ j ∈ s, apH (q^j))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp (hs (mem_insert_self j s))
      have hinv := Ring.mul_inverse_cancel _ (ctx.unit j hlo hhi)
      have hb : apB (q^j)^2 = apH (q^j) - apB (q^j) := by
        unfold apB apH
        linear_combination -(q^j * Ring.inverse (1 - q^j)) * hinv
      rw [prod_insert hj, sum_insert hj, sum_insert hj, mul_left_comm,
        ih ((Finset.subset_insert j s).trans hs)]
      exact step _ _ _ _ hb
  exact expand _ (Finset.Subset.refl _)

theorem apPowExp {q : R} {m : ℕ} (h : ApCtx q m) (t : ℕ) :
    2 * ((q^m)^t - 1) = 2 * (t:R) * apD q m + t * ((t:R)-1) * apD q m^2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hc := h.cube
    rw [pow_succ (q^m) t, Nat.cast_succ]
    unfold apD at hc ih ⊢
    linear_combination (q^m) * ih + (t:R) * ((t:R)-1) * hc

theorem apNumExp {q : R} {m : ℕ} (h : ApCtx q m) (a t : ℕ) :
    12 * apNum ((q^m)^a) (t+1) =
      ((t:R)+1) * (12 + 6*(a:R)*t*apD q m +
        ((a:R)^2*t*(2*(t:R)+1) - 3*(a:R)*t)*apD q m^2) := by
  induction t with
  | zero => simp [apNum]
  | succ t ih =>
    have hp := apPowExp h (a * (t+1))
    rw [pow_mul (q^m) a (t+1), Nat.cast_mul, Nat.cast_succ] at hp
    have hs : apNum ((q^m)^a) (t+1+1) =
        apNum ((q^m)^a) (t+1) + ((q^m)^a)^(t+1) :=
      sum_range_succ (fun i => ((q^m)^a)^i) (t+1)
    rw [hs, Nat.cast_succ]
    linear_combination ih + 6 * hp

theorem apFexp [Algebra ℚ R] {q : R} {m : ℕ} (h : ApCtx q m) (t : ℕ) :
    8 * (∏ j ∈ Ico 1 m, (1-((q^m)^t-1)*apB (q^j))) =
      8 + 4*((m:R)-1)*t*apD q m +
      ((((m:R)-1)*t)*(((m:R)-1)*t-2)+8*apC R m*t*((t:R)+1))*apD q m^2 := by
  let D := apD q m
  let z := (q^m)^t - 1
  let T : R := t
  let L := (m:R) - 1
  let C := apC R m
  let B := ∑ j ∈ Ico 1 m, apB (q^j)
  let H := ∑ j ∈ Ico 1 m, apH (q^j)
  have hu : IsUnit (2:R) := by
    simpa using (apUnitN (R := R) 2 (by decide))
  have hc : D^3 = 0 := h.cube
  have hz : 2*z = 2*T*D + T*(T-1)*D^2 := apPowExp h t
  have hd : D*z = T*D^2 := by
    apply hu.mul_left_cancel
    linear_combination D*hz + T*(T-1)*hc
  have hd2 : D^2*z = 0 := by
    linear_combination D*hd + T*hc
  have hzz : z^2 = T^2*D^2 := by
    apply hu.mul_left_cancel
    linear_combination z*hz + 2*T*hd + T*(T-1)*hd2
  have hz3 : z^3 = 0 := by
    rw [pow_succ, hzz, mul_assoc, hd2, mul_zero]
  have hb : 2*D*B = -L*D + D^2*H := apSumB h
  have hh : D^2*H = -2*C*D^2 := apSumH h
  have hb2 : 2*D^2*B = -L*D^2 := by
    linear_combination D*hb + H*hc
  have hbb : 4*D^2*B^2 = L^2*D^2 := by
    linear_combination (2*B-L)*hb2
  have hzb : 4*z*B = -2*T*L*D - (4*C*T + L*T*(T-1))*D^2 := by
    linear_combination 2*B*hz + 2*T*hb + 2*T*hh + T*(T-1)*hb2
  have hf := apProdExp h z hz3
  rw [hzz] at hf
  linear_combination 4*hf - 2*hzb + T^2*hbb + 2*T^2*hb2 - 4*T^2*hh

theorem apBlock [Algebra ℚ R] (h : ApCtx q m) (t : ℕ) :
    apE q m t = apP q m * apNum ((q^m)^m) (t+1) * (1-apC R m*(t:R)*apD q m^2) := by
  have apBlock_mul (D x y u v : R) (hd : D^3 = 0) :
      (12 + x*D + y*D^2) * (8 + u*D + v*D^2) =
        96 + (8*x + 12*u)*D + (8*y + x*u + 12*v)*D^2 := by
    linear_combination (x*v + y*u + y*v*D) * hd

  have apBlock_coeff (D M t c : R) (hd : D^3 = 0) (hc : 24*c = M^2 - 1) :
      (12 + 6*t*D + (t*(2*t+1)-3*t)*D^2) *
        (8 + 4*(M-1)*t*D + (((M-1)*t)*((M-1)*t-2)+8*c*t*(t+1))*D^2) =
      (12 + 6*M*t*D + (M^2*t*(2*t+1)-3*M*t)*D^2) * (8*(1-c*t*D^2)) := by
    rw [show 8*(1-c*t*D^2) = 8 + 0*D + (-8*c*t)*D^2 by ring,
      apBlock_mul _ _ _ _ _ hd, apBlock_mul _ _ _ _ _ hd]
    linear_combination 4*t*(t+2)*D^2 * hc

  have hp : (∏ j ∈ Ico 1 m, (1-q^j*(q^m)^t)) =
      apP q m * ∏ j ∈ Ico 1 m, (1-((q^m)^t-1)*apB (q^j)) := by
    rw [apP, ← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
    have hb : (1-q^j)*apB (q^j) = q^j := by
      rw [apB, mul_left_comm, Ring.mul_inverse_cancel _ (h.unit j hj₁ hj₂), mul_one]
    linear_combination ((q^m)^t-1) * hb
  rw [apE, hp, mul_left_comm, mul_assoc (apP q m)]
  apply congrArg (apP q m * ·)
  have hu : IsUnit (96:R) := by
    simpa using (apUnitN (R := R) 96 (by decide))
  apply hu.mul_left_cancel
  have hn := apNumExp h 1 t
  simp only [pow_one, Nat.cast_one, one_pow, one_mul, mul_one] at hn
  calc
    _ = (12 * apNum (q^m) (t+1)) *
        (8 * ∏ j ∈ Ico 1 m, (1-((q^m)^t-1)*apB (q^j))) := by ring
    _ = (12 * apNum ((q^m)^m) (t+1)) * (8*(1-apC R m*(t:R)*apD q m^2)) := by
      rw [hn, apFexp h t, apNumExp h m t, mul_assoc ((t:R)+1), mul_assoc ((t:R)+1)]
      exact congrArg (((t:R)+1) * ·) (apBlock_coeff _ _ _ _ h.cube (apCeq m))
    _ = _ := by ring

theorem apLj [Algebra ℚ R] (h : ApCtx q m) (a b : ℕ) (hb : b ≤ a) :
    apChoose q (m*a) (m*b) =
      apChoose ((q^m)^m) a b * (1-apC R m*(b:R)*((a:R)-b)*apD q m^2) := by
  induction b with
  | zero => simp [apChoose]
  | succ b ih =>
    have hba : b < a := hb
    have hp : IsUnit (apP q m) := by
      apply IsUnit.prod_iff.mpr
      intro j hj
      exact h.unit j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
    have he : IsUnit (apE q m b) := by
      rw [apBlock h]
      exact (hp.mul (apUnitNum h m (b+1) (Nat.succ_pos b))).mul
        (apUnitC h (apC R m * b))
    -- The two second-order corrections add, since their product contains D^4.
    have hc (x y : R) :
        (1-apC R m*x*apD q m^2) * (1-apC R m*y*apD q m^2) =
          1-apC R m*(x+y)*apD q m^2 := by
      linear_combination (apC R m^2*x*y*apD q m) * h.cube
    have hf : ((a-b-1:ℕ):R) + (b:R)*((a:R)-b) =
        (b:R) + (b.succ:R)*((a:R)-b.succ) := by
      rw [Nat.cast_sub (show 1 ≤ a-b by omega), Nat.cast_sub hba.le,
        Nat.cast_one, Nat.cast_succ]
      ring
    apply he.mul_left_cancel
    rw [apCross q h.pos hba, ih hba.le, apBlock h, apBlock h,
      show a-b-1+1 = a-b by omega,
      mul_mul_mul_comm (apP q m * _) _ (apChoose _ a b),
      mul_mul_mul_comm (apP q m * _) _ (apChoose _ a b.succ),
      mul_assoc (apP q m) _ (apChoose _ a b),
      mul_assoc (apP q m) _ (apChoose _ a b.succ), apRec _ hba.le,
      mul_assoc (apC R m) (b:R) ((a:R)-b),
      mul_assoc (apC R m) (b.succ:R) ((a:R)-b.succ), hc, hc, hf]

theorem apDropM [Algebra ℚ R] (h : ApCtx q m) (a b : ℕ) (hb : b ≤ a) :
    apD q m^2 * apChoose q (m*a) (m*b) = apD q m^2 * (a.choose b : R) := by
  rw [apLj, ← mul_assoc, apDropG h] <;> try assumption
  linear_combination -(apD q m * (a.choose b:R) * apC R m * b * ((a:R)-b)) * h.cube

theorem apDropTop {R : Type} [CommRing R] [Algebra ℚ R] {q : R} {m : ℕ}
    (ctx : ApCtx q m) (a b s : ℕ) (hb : b ≤ a) (hs : s < m) :
    apD q m^2 * apChoose q (m*a+s) (m*b) = apD q m^2 * (a.choose b : R) := by
  induction s with
  | zero => exact apDropM ctx a b hb
  | succ s ih =>
    have hmb : m*b ≤ m*a := Nat.mul_le_mul_left m hb
    have step := congrArg (fun y => (1-q)*y)
      (apTop q (n := m*a+s) (k := m*b) (by omega))
    have hpow (t : ℕ) : q^(m*t+s+1) = q^s.succ*(q^m)^t := by
      rw [show m*t+s+1 = s.succ+m*t by omega, pow_add, pow_mul]
    rw [← mul_assoc, ← mul_assoc, apTel, apTel,
        show m*a+s+1-m*b = m*(a-b)+s+1 by rw [Nat.mul_sub]; omega,
        hpow, hpow, Nat.add_assoc (m*a) s 1] at step
    have coeff (t : ℕ) :
        apD q m^2 * (1-q^s.succ*(q^m)^t) = apD q m^2 * (1-q^s.succ) := by
      rw [mul_sub, mul_left_comm _ (q^s.succ), apShift ctx, mul_sub,
          mul_comm (q^s.succ)]
    rw [← ih (by omega)]
    apply (apUshift ctx s.succ (a-b) (Nat.succ_pos _) hs).mul_left_cancel
    rw [mul_left_comm _ (apD q m^2), step, mul_left_comm _ (apD q m^2),
        ← mul_assoc, ← mul_assoc, coeff, coeff]

theorem apPair {R : Type} [CommRing R] [Algebra ℚ R] {q : R} {m : ℕ}
    (h : ApCtx q m) (a c k j : ℕ)
    (ha : k < a) (hc : k < c) (hj : 0 < j) (hm : j < m) :
    q^(j^2) * apChoose q (m*a) (m*k+j) * apChoose q (m*c) (m*k+j) =
      apD q m ^ 2 * apH (q^j) *
        (((k:R)+1)^2 * (a.choose (k+1):R) * (c.choose (k+1):R)) := by
  have apPairMul (d : R) {u v x y : R}
      (hu : d * u = d * x) (hv : d * v = d * y) :
      d * (u * v) = d * (x * y) := by
    rw [← mul_assoc, hu, mul_right_comm, hv, mul_right_comm, mul_assoc]

  -- At the first step each Gaussian binomial contributes one factor of 1 - q^m.
  have apPairStart (n : ℕ) (hk : k < n) :
      apD q m ^ 2 * (apNum (q^m) (n-k) * apChoose q (m*n) (m*k)) =
        apD q m ^ 2 * ((n.choose (k+1) : R) * ((k:R)+1)) := by
    have hn := apDropNum h 1 (n-k)
    rw [pow_one] at hn
    rw [apPairMul _ hn (apDropM h n k hk.le), mul_comm (↑(n-k) : R),
        ← Nat.cast_mul, ← Nat.choose_succ_right_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

  -- The shifted denominator is a unit. Once multiplied by D² its shift disappears.
  have apPairFinish (j : ℕ) (w z : R)
      (hj : 0 < j) (hm : j < m)
      (hw : (1-q^j*(q^m)^k)^2 * w = apD q m ^ 2 * q^j * z) :
      w = apD q m ^ 2 * apH (q^j) * z := by
    have hd : apD q m ^ 2 * (1-q^j*(q^m)^k) = apD q m ^ 2 * (1-q^j) := by
      rw [mul_sub, mul_sub, mul_left_comm _ (q^j), apShift h k, mul_comm (q^j)]
    have hh : (1-q^j)^2 * apH (q^j) = q^j := by
      rw [apH, mul_left_comm, ← mul_pow, Ring.mul_inverse_cancel _ (h.unit j hj hm),
        one_pow, mul_one]
    apply ((apUshift h j k hj hm).pow 2).mul_left_cancel
    rw [hw, ← mul_assoc, ← mul_assoc, mul_comm _ (apD q m ^ 2), pow_two (1-_),
      apPairMul _ hd hd, ← pow_two, mul_assoc (apD q m ^ 2) _ (apH _), hh]

  let Y (n t : ℕ) := apChoose q (m*n) (m*k+t)
  let W (t : ℕ) := q^(t^2) * Y a t * Y c t
  let P (n t : ℕ) := q^t * (1-q^(m*(n-k)-t))
  let K := ((k:R)+1)^2 * (a.choose (k+1):R) * (c.choose (k+1):R)
  have bound (n t : ℕ) (hn : k < n) (ht : t < m) : t ≤ m*(n-k) :=
    ht.le.trans (Nat.le_mul_of_pos_right m (by omega))
  have step (n t : ℕ) (hn : k < n) (ht : t < m) :
      (1-q^(t+1)*(q^m)^k) * Y n (t+1) = (1-q^(m*(n-k)-t)) * Y n t := by
    have hb := bound n t hn ht
    rw [Nat.mul_sub] at hb
    have hl := Nat.mul_le_mul_left m hn.le
    have hr := congrArg (fun x => (1-q)*x)
      (apRec q (n := m*n) (k := m*k+t) (by omega))
    rw [← mul_assoc, ← mul_assoc, apTel, apTel,
      Nat.sub_add_eq, ← Nat.mul_sub] at hr
    dsimp only [Y]
    rw [← pow_mul, ← pow_add, Nat.add_comm (t+1), ← Nat.add_assoc]
    exact hr
  -- Multiplying the two recurrences absorbs the extra q^(2*t+1) into q and both P factors.
  have rel (t : ℕ) (ht : t < m) :
      (1-q^(t+1)*(q^m)^k)^2 * W (t+1) = q * (P a t * P c t) * W t := by
    dsimp only [W, P]
    rw [show (t+1)^2 = 1+t+t+t^2 by ring, pow_add q (1+t+t), pow_add q (1+t),
      pow_add q 1, pow_one, pow_two (1-_)]
    calc
      _ = q * q^t * q^t * q^(t^2) * ((1-q^(t+1)*(q^m)^k) * Y a (t+1)) *
        ((1-q^(t+1)*(q^m)^k) * Y c (t+1)) := by ac_rfl
      _ = _ := by rw [step a t ha ht, step c t hc ht]; ac_rfl
  change W j = apD q m ^ 2 * apH (q^j) * K
  induction j with
  | zero => omega
  | succ j ih =>
    apply apPairFinish (j+1) _ _ hj hm
    rw [rel j (by omega)]
    by_cases hz : j = 0
    · subst j
      let Z (n : ℕ) := apNum (q^m) (n-k) * apChoose q (m*n) (m*k)
      have hZ (n : ℕ) : P n 0 * Y n 0 = -(apD q m) * Z n := by
        dsimp only [P, Y, Z]
        rw [pow_zero, one_mul, Nat.sub_zero, Nat.add_zero, pow_mul, ← apTel,
          mul_assoc, apD, neg_sub]
      calc
        _ = q * ((P a 0 * Y a 0) * (P c 0 * Y c 0)) := by
          dsimp only [W]
          rw [show (0:ℕ)^2 = 0 by rfl, pow_zero, one_mul]
          ac_rfl
        _ = q * (apD q m ^ 2 * (Z a * Z c)) := by
          rw [hZ, hZ, mul_mul_mul_comm, neg_mul_neg, ← pow_two]
        _ = _ := by
          dsimp only [Z, K]
          rw [apPairMul _ (apPairStart a ha) (apPairStart c hc), pow_one]
          ring
    · have hj' : 0 < j := by omega
      have hm' : j < m := by omega
      have hp (n : ℕ) (hn : k < n) :
          apD q m ^ 2 * P n j = apD q m ^ 2 * (q^j-1) := by
        dsimp only [P]
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (bound n j hn hm'),
          pow_mul, mul_sub, apShift h, mul_sub, mul_one]
      have hh : (q^j-1)^2 * apH (q^j) = q^j := by
        rw [← neg_sub, neg_sq, apH, mul_left_comm, ← mul_pow,
          Ring.mul_inverse_cancel _ (h.unit j hj' hm'), one_pow, mul_one]
      rw [ih hj' hm']
      calc
        _ = q * (apD q m ^ 2 * (P a j * P c j)) * apH (q^j) * K := by ac_rfl
        _ = _ := by
          rw [apPairMul _ (hp a ha) (hp c hc), ← pow_two, mul_assoc q,
            mul_assoc (apD q m ^ 2), hh, pow_succ q j]
          ac_rfl

theorem apTransfer {R : Type} [CommRing R] {u : Rˣ} {m : ℕ}
    (ctx : ApCtx (u:R) m) {α : ApPoly} (good : ApGood α)
    (a b c d k j : ℕ) (Y Z : R)
    (h : (u:R)^(j^2)*Y = apD (u:R) m^2*Z) :
    ((u ^ (apEval α (↑(m*a):ℤ) (↑(m*b):ℤ) (↑(m*c):ℤ) (↑(m*d):ℤ)
      (↑(m*k+j):ℤ)) : Rˣ) : R)*Y = apD (u:R) m^2*Z := by
  have hdvd : (m:ℤ) ∣ apEval α (↑(m*a)) (↑(m*b)) (↑(m*c)) (↑(m*d))
      (↑(m*k+j)) - ↑(j^2) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp
    rw [Nat.cast_pow, ← good.2]
    let f := Int.castRingHom (ZMod m)
    change f (apEval α 0 0 0 0 j) =
      f (apEval α (↑(m*a)) (↑(m*b)) (↑(m*c)) (↑(m*d)) (↑(m*k+j)))
    unfold apEval
    rw [MvPolynomial.eval₂_comp, MvPolynomial.eval₂_comp]
    apply congrArg (fun g : Fin 5 → ZMod m => MvPolynomial.eval₂ f g α)
    funext i
    fin_cases i <;> simp [f]
  obtain ⟨t, ht⟩ := hdvd
  have hs : apD (u:R) m^2 * (↑((u^m)^t) : R) = apD (u:R) m^2 := by
    cases t with
    | ofNat n => exact apShift ctx n
    | negSucc n =>
      rw [zpow_negSucc, Units.mul_inv_eq_iff_eq_mul]
      exact (apShift ctx (n+1)).symm
  rw [sub_eq_iff_eq_add.mp ht, zpow_add, zpow_mul, zpow_natCast, zpow_natCast,
      Units.val_mul, Units.val_pow_eq_pow_val u (j^2), mul_assoc, h, ← mul_assoc,
      mul_comm _ (apD (u:R) m^2), hs]

theorem apDiag [Algebra ℚ R] {u : Rˣ} {m : ℕ} (h : ApCtx (u:R) m)
    {α : ApPoly} (hα : ApGood α) (a b c d k : ℕ) (hk : k ≤ apLimit a b c d) :
    apW u α (m*a) (m*b) (m*c) (m*d) (m*k) =
      apW (u^(m^2)) α a b c d k -
        apC R m * apD (u:R) m^2 * ((a:R)*b + (c:R)*d - 2*(k:R)^2) *
          apW (1:Rˣ) α a b c d k := by
  simp only [apLimit, le_min_iff] at hk
  obtain ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ := hk
  let v : Rˣ := u^(m^2)
  let M : R := (a:R)*b + (c:R)*d - 2*(k:R)^2
  let F (x : R) := 1 - apC R m*x*apD (u:R) m^2
  have hv : (v:R) = ((u:R)^m)^m := by
    dsimp only [v]
    rw [Units.val_pow_eq_pow_val, pow_two m, pow_mul]
  have scale :
      u ^ (apEval α (m*a : ℕ) (m*b : ℕ) (m*c : ℕ) (m*d : ℕ) (m*k : ℕ)) =
        v ^ (apEval α a b c d k) := by
    simp only [Nat.cast_mul]
    rw [hα.1, zpow_mul, ← Nat.cast_pow, zpow_natCast]
  -- Cross terms between two corrections contain D⁴.
  have merge (x y i j : R) : x * F i * (y * F j) = x * y * F (i+j) := by
    rw [mul_mul_mul_comm]
    apply congrArg (fun z : R => x*y*z)
    dsimp only [F]
    linear_combination (apC R m^2 * i * j * apD (u:R) m) * h.cube
  have gauss (n r : ℕ) (hr : r ≤ n) :
      apChoose (u:R) (m*n) (m*r) = apChoose (v:R) n r * F ((r:R)*((n:R)-r)) := by
    dsimp only [F]
    rw [apLj h n r hr, hv, mul_assoc (apC R m) (r:R) ((n:R)-r)]
  have coeff : (k:R)*((a:R)-k) + (k:R)*((c:R)-k) +
      (a:R)*(((a+b-k : ℕ):R)-a) + (c:R)*(((c+d-k : ℕ):R)-c) = M := by
    rw [Nat.cast_sub (show k ≤ a+b by omega), Nat.cast_sub (show k ≤ c+d by omega),
      Nat.cast_add, Nat.cast_add]
    dsimp only [M]
    ring
  have prod : apProd (u:R) (m*a) (m*b) (m*c) (m*d) (m*k) =
      apProd (v:R) a b c d k * F M := by
    unfold apProd
    rw [← Nat.mul_add, ← Nat.mul_sub, ← Nat.mul_add, ← Nat.mul_sub,
      gauss a k ha, gauss c k hc, gauss (a+b-k) a (by omega),
      gauss (c+d-k) c (by omega), merge, merge, merge, coeff]
  -- Multiplication by D² makes the full Laurent weight specialize to 1.
  have natpow (t : ℕ) : apD (u:R) m^2 * ((v^t : Rˣ):R) = apD (u:R) m^2 := by
    rw [Units.val_pow_eq_pow_val, hv, ← pow_mul ((u:R)^m), apShift h]
  have intpow (z : ℤ) :
      apD (u:R) m^2 * ((v^z : Rˣ):R) = apD (u:R) m^2 * 1 := by
    rw [mul_one]
    cases z with
    | ofNat t =>
      change apD (u:R) m^2 * ((v^(t:ℤ) : Rˣ):R) = apD (u:R) m^2
      rw [zpow_natCast, natpow]
    | negSucc t =>
      rw [zpow_negSucc]
      have hinv := congrArg (fun x : R => x * (((v^(t+1))⁻¹ : Rˣ):R)) (natpow (t+1))
      rw [mul_assoc, Units.mul_inv, mul_one] at hinv
      exact hinv.symm
  have drop : apD (u:R) m^2 * apW v α a b c d k =
      apD (u:R) m^2 * apW (1:Rˣ) α a b c d k := by
    have combine {x y w z : R} (hx : apD (u:R) m^2 * x = apD (u:R) m^2 * w)
        (hy : apD (u:R) m^2 * y = apD (u:R) m^2 * z) :
        apD (u:R) m^2 * (x*y) = apD (u:R) m^2 * (w*z) := by
      rw [← mul_assoc, hx, mul_right_comm, hy, mul_right_comm, mul_assoc]
    have factor (n r : ℕ) : apD (u:R) m^2 * apChoose (v:R) n r =
        apD (u:R) m^2 * apChoose 1 n r := by
      rw [hv, apDropG h, apOne]
    simp only [apW, one_zpow, Units.val_one, apProd]
    exact combine (intpow _) (combine (combine (combine (factor a k) (factor c k))
      (factor (a+b-k) a)) (factor (c+d-k) c))
  have weight : apW u α (m*a) (m*b) (m*c) (m*d) (m*k) = apW v α a b c d k * F M := by
    unfold apW
    rw [scale, prod, mul_assoc]
  rw [weight]
  dsimp only [F]
  rw [mul_sub, mul_one]
  apply congrArg (fun x : R => apW v α a b c d k - x)
  calc
    _ = apC R m * M * (apD (u:R) m^2 * apW v α a b c d k) := by ac_rfl
    _ = _ := by
      rw [drop]
      dsimp only [M]
      ac_rfl

theorem apOff [Algebra ℚ R] {u : Rˣ} (h : ApCtx (u:R) m) {α : ApPoly}
    (hα : ApGood α) (a b c d k j : ℕ) (hk : k < apLimit a b c d)
    (hj : 0 < j) (hm : j < m) :
    apW u α (m*a) (m*b) (m*c) (m*d) (m*k+j) =
      apD (u:R) m^2 * apH ((u:R)^j) * ((k:R)+1)^2 * apW (1:Rˣ) α a b c d (k+1) := by
  simp only [apLimit, lt_min_iff] at hk
  obtain ⟨⟨ha, hb⟩, hc, hd⟩ := hk
  have drop (x y : ℕ) (hy : k < y) :
      apD (u:R) m^2 * apChoose (u:R) (m*x+m*y-(m*k+j)) (m*x) =
        apD (u:R) m^2 * ((x+y-(k+1)).choose x : R) := by
    have bound := Nat.mul_le_mul_left m (show k+1 ≤ y from hy)
    rw [Nat.mul_add, Nat.mul_one] at bound
    have top : m*x+m*y-(m*k+j) = m*(x+y-(k+1))+(m-j) := by
      rw [Nat.mul_sub, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    rw [top]
    exact apDropTop h _ _ _ (by omega) (by omega)
  simp only [apW, apProd, one_zpow, Units.val_one, one_mul, apOne]
  rw [mul_assoc (apD (u:R) m^2), mul_assoc (apD (u:R) m^2)]
  apply apTransfer h hα a b c d k j
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, apPair h a c k j ha hc hj hm,
      mul_assoc (apD (u:R) m^2),
      mul_right_comm (apD (u:R) m^2) _ (apChoose _ _ _), drop a b hb,
      mul_assoc (apD (u:R) m^2),
      mul_right_comm (apD (u:R) m^2) _ (apChoose _ _ _), drop c d hd]
  ac_rfl

theorem apTotal {R : Type} [CommRing R] [Algebra ℚ R] {u : Rˣ} {m : ℕ}
    (h : ApCtx (u:R) m) {α : ApPoly} (hα : ApGood α) (a b c d : ℕ) :
    apA u α (m*a) (m*b) (m*c) (m*d) =
      apA (u^(m^2)) α a b c d -
        apC R m * apD (u:R) m^2 * ((a:R)*b + (c:R)*d) * apA (1:Rˣ) α a b c d := by
  have hlim : apLimit (m*a) (m*b) (m*c) (m*d) = m * apLimit a b c d := by
    simp only [apLimit, mul_min_of_nonneg _ _ (Nat.zero_le m)]
  -- Group the open interval with its right endpoint so their quadratic terms cancel.
  have splitBlock (f : ℕ → R) (k : ℕ) :
      (∑ i ∈ range (m*(k+1)+1), f i) =
        (∑ i ∈ range (m*k+1), f i) + (∑ j ∈ Ico 1 m, f (m*k+j)) + f (m*(k+1)) := by
    have hle : m*k+1 ≤ m*(k+1) := by
      rw [Nat.mul_succ]
      exact Nat.add_le_add_left h.pos _
    rw [sum_range_succ, ← sum_range_add_sum_Ico f hle, sum_Ico_add,
      Nat.add_comm 1 (m*k), Nat.add_comm m (m*k), ← Nat.mul_succ]
  have offBlock (k : ℕ) (hk : k < apLimit a b c d) :
      (∑ j ∈ Ico 1 m, apW u α (m*a) (m*b) (m*c) (m*d) (m*k+j)) =
        -2 * apC R m * apD (u:R) m^2 * ((k:R)+1)^2 * apW (1:Rˣ) α a b c d (k+1) := by
    rw [← apSumH h, mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl ?_
    intro j hj
    exact apOff h hα a b c d k j hk (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
  have totals (n : ℕ) (hn : n ≤ apLimit a b c d) :
      (∑ i ∈ range (m*n+1), apW u α (m*a) (m*b) (m*c) (m*d) i) =
        (∑ i ∈ range (n+1), apW (u^(m^2)) α a b c d i) -
          apC R m * apD (u:R) m^2 * ((a:R)*b + (c:R)*d) *
            (∑ i ∈ range (n+1), apW (1:Rˣ) α a b c d i) := by
    induction n with
    | zero =>
      simpa only [Nat.mul_zero, Nat.zero_add, sum_range_one, Nat.cast_zero,
        zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] using apDiag h hα a b c d 0 hn
    | succ k ih =>
      rw [splitBlock, ih (Nat.le_of_succ_le hn), offBlock k hn, apDiag h hα a b c d (k+1) hn,
        sum_range_succ _ (k+1), sum_range_succ _ (k+1), Nat.cast_succ]
      ring
  unfold apA
  rw [hlim]
  exact totals _ le_rfl

theorem apContext {R : Type} [CommRing R] [Algebra ℚ R] (q : R) {m : ℕ}
    (hm : 0 < m) (hq : (Polynomial.aeval q (Polynomial.cyclotomic m ℚ))^3 = 0) :
    ApCtx q m := by
  refine ⟨hm, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := Polynomial.cyclotomic.dvd_X_pow_sub_one m ℚ
    have he := congrArg (Polynomial.aeval q) hp
    rw [map_sub, Polynomial.aeval_X_pow, map_one, map_mul] at he
    rw [apD, he, mul_pow, hq, zero_mul]
  · intro j hj hjm
    have hc : IsCoprime (Polynomial.cyclotomic m ℚ) (Polynomial.X ^ j - 1) := by
      rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hj ℚ]
      refine IsCoprime.prod_right fun d hd => Polynomial.cyclotomic.isCoprime_rat ?_
      exact (lt_of_le_of_lt (Nat.le_of_dvd hj (Nat.mem_divisors.mp hd).1) hjm).ne'
    have hc3 : IsCoprime (Polynomial.cyclotomic m ℚ ^ 3) (Polynomial.X ^ j - 1) :=
      hc.pow_left
    have he := hc3.map (Polynomial.aeval q).toRingHom
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_pow,
      map_sub, Polynomial.aeval_X, map_one, hq] at he
    rw [← neg_sub (q^j) 1]
    exact (isCoprime_zero_left.mp he).neg

theorem apUnitValue (α : ApPoly) (a b c d : ℕ) :
    apA (1:Rˣ) α a b c d = (apOrd a b c d : R) := by
  simp only [apA, apOrd, apW, one_zpow, Units.val_one, one_mul, apProd, apOne,
    Nat.cast_sum, Nat.cast_mul]

theorem apAmap {S : Type} [CommRing S] (f : R →+* S) (u : Rˣ) (α : ApPoly)
    (a b c d : ℕ) : f (apA u α a b c d) =
      apA (Units.map f.toMonoidHom u) α a b c d := by
  have e (z : ℤ) : f ((u^z : Rˣ) : R) = ((Units.map f.toMonoidHom u ^ z : Sˣ) : S) := by
    rw [← map_zpow]
    rfl
  have he : (↑(Units.map f.toMonoidHom u) : S) = f (u:R) := rfl
  simp only [apA, apW, apProd, map_sum, map_mul, apMap, e, he]

theorem apResidue [Algebra ℚ R] (f : ApL →+* R) (α : ApPoly) (hg : ApGood α)
    (m a b c d : ℕ) (hm : 0 < m)
    (hf : f ((Polynomial.toLaurent (Polynomial.cyclotomic m ℚ))^3) = 0) :
    f (apA apX α (m*a) (m*b) (m*c) (m*d) - apA (apX^(m^2)) α a b c d +
      apC ApL m * ((apX : ApL)^m - 1)^2 * ((a:ApL)*b + (c:ApL)*d) *
      apA (1 : ApLˣ) α a b c d) = 0 := by
  have ev : (Polynomial.aeval (f (apX : ApL)) : Polynomial ℚ →ₐ[ℚ] R).toRingHom =
      f.comp Polynomial.toLaurent := by
    apply Polynomial.ringHom_ext
    · intro y
      change Polynomial.aeval (f (apX : ApL)) (Polynomial.C y) = f (Polynomial.toLaurent (Polynomial.C y))
      rw [Polynomial.aeval_C, Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap,
        RingHom.map_rat_algebraMap]
    · change Polynomial.aeval (f (apX : ApL)) (Polynomial.X : Polynomial ℚ) =
        f (Polynomial.toLaurent Polynomial.X)
      rw [Polynomial.aeval_X, Polynomial.toLaurent_X]
      exact congrArg f (LaurentPolynomial.isUnit_T (R := ℚ) 1).unit_spec
  have h : ApCtx ((Units.map f.toMonoidHom apX : Rˣ) : R) m := by
    apply apContext _ hm
    change (Polynomial.aeval (f (apX:ApL)) : Polynomial ℚ →ₐ[ℚ] R).toRingHom
      (Polynomial.cyclotomic m ℚ) ^ 3 = 0
    rw [ev, RingHom.comp_apply, ← map_pow, hf]
  have eq := apTotal h hg a b c d
  simp only [map_add, map_sub, map_mul, apAmap, map_pow, map_one, map_natCast,
    apC, RingHom.map_rat_algebraMap]
  have he : (↑(Units.map f.toMonoidHom apX) : R) = f (apX:ApL) := rfl
  simp only [apC, apD, he] at eq
  rw [eq]
  ring

theorem prove_claim_1 : claim_1 := by
  intro α hg m hm a b c d
  refine ⟨apUnitValue α a b c d, ?_⟩
  let s : ApL := (Polynomial.toLaurent (Polynomial.cyclotomic m ℚ))^3
  apply (Ideal.Quotient.eq_zero_iff_dvd s _).mp
  exact apResidue _ α hg m a b c d hm ((Ideal.Quotient.eq_zero_iff_dvd s s).mpr (dvd_refl _))

end Audit.A11353
