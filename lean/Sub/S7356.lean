import Mathlib
import Audit.A5956

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7356

open Audit.A5956

theorem claim4_aux : claim_4 := by
  intro F _ _ ξ hξ hgen n hn lam mu hlam hmu hIso
  classical
  set ξu : Fˣ := Units.mk0 ξ hξ with hξu
  have key : ∀ (a b : F) (ha : a ≠ 0) (hb : b ≠ 0), IsomN n a b →
      Subgroup.closure {Units.mk0 b hb, ξu ^ n} ≤ Subgroup.closure {Units.mk0 a ha, ξu ^ n} := by
    intro a b ha hb hiso
    obtain ⟨φ, hφ⟩ := hiso
    have hwt : ∀ x : QAlg F n b, hamW n a (φ x) = hamW n b x := by
      intro x
      have h := hφ x 0
      simpa using h
    have hXw : hamW n b (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C b}) Polynomial.X) = 1 := by
      rw [hamW_mk hn]
      by_cases hn1 : n = 1
      · rw [hn1]
        simp only [modPoly, pow_one]
        rw [Polynomial.modByMonic_X_sub_C_eq_C_eval]
        simp [hb]
      · have hn2 : 1 < n := by omega
        rw [modPoly_eq_self_of_natDegree_lt hn (by simpa using hn2)]
        rw [Polynomial.support_X, Finset.card_singleton]
    set y : QAlg F n a := φ (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C b}) Polynomial.X) with hy
    have hyw : (repOf n a y).support.card = 1 := by
      have h := hwt (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C b}) Polynomial.X)
      rw [← hy] at h
      exact h.trans hXw
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hyw
    have hcoeff : (repOf n a y).coeff j ≠ 0 := by
      rw [← Polynomial.mem_support_iff, hj]
      exact Finset.mem_singleton_self j
    have hrep : repOf n a y = Polynomial.C ((repOf n a y).coeff j) * Polynomial.X ^ j := by
      nth_rewrite 1 [Polynomial.as_sum_support_C_mul_X_pow (repOf n a y)]
      rw [hj, Finset.sum_singleton]
    have hy_eq : y = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C a})
        (Polynomial.C ((repOf n a y).coeff j) * Polynomial.X ^ j) := by
      conv_lhs => rw [← repOf_spec n a y, hrep]
    have hy_pow1 : y ^ n = algebraMap F (QAlg F n a) (((repOf n a y).coeff j) ^ n * a ^ j) := by
      conv_lhs => rw [hy_eq]
      exact mk_C_mul_X_pow_J_eq (n := n) (lam := a) ((repOf n a y).coeff j) j
    have hy_pow2 : y ^ n = algebraMap F (QAlg F n a) b := by
      rw [hy, ← map_pow, mk_X_pow_eq]
      exact AlgEquiv.commutes φ b
    have hbeq : b = ((repOf n a y).coeff j) ^ n * a ^ j := by
      have h1 : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C a}) (Polynomial.C b)
          = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C a})
            (Polynomial.C (((repOf n a y).coeff j) ^ n * a ^ j)) := by
        rw [← algebraMap_quot_C, ← hy_pow2, hy_pow1, algebraMap_quot_C]
      have h2 := eq_of_mk_eq_of_natDegree_lt h1
        (n := n) (lam := a) (p := Polynomial.C b) (q := Polynomial.C _)
        (by rw [Polynomial.natDegree_C]; exact hn) (by rw [Polynomial.natDegree_C]; exact hn)
      exact Polynomial.C_inj.mp h2
    have hmem : Units.mk0 b hb ∈ Subgroup.closure {Units.mk0 a ha, ξu ^ n} := by
      have hbeq' : Units.mk0 b hb = Units.mk0 (((repOf n a y).coeff j) ^ n * a ^ j)
          (mul_ne_zero (pow_ne_zero n hcoeff) (pow_ne_zero j ha)) := by
        apply Units.ext
        simp only [Units.val_mk0]
        exact hbeq
      rw [hbeq']
      have hprod : Units.mk0 (((repOf n a y).coeff j) ^ n * a ^ j)
            (mul_ne_zero (pow_ne_zero n hcoeff) (pow_ne_zero j ha))
          = Units.mk0 ((repOf n a y).coeff j) hcoeff ^ n * Units.mk0 a ha ^ j := by
        apply Units.ext
        simp only [Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val]
      rw [hprod]
      have hcn : Units.mk0 ((repOf n a y).coeff j) hcoeff ^ n
          ∈ Subgroup.closure {Units.mk0 a ha, ξu ^ n} := by
        have hzle : Subgroup.zpowers (ξu ^ n) ≤ Subgroup.closure {Units.mk0 a ha, ξu ^ n} := by
          rw [Subgroup.zpowers_eq_closure]
          apply Subgroup.closure_mono
          intro z hz
          rw [Set.mem_singleton_iff] at hz
          rw [hz]
          exact Set.mem_insert_iff.mpr (Or.inr rfl)
        apply hzle
        obtain ⟨e, he⟩ := hgen ((repOf n a y).coeff j) hcoeff
        have hce : Units.mk0 ((repOf n a y).coeff j) hcoeff = ξu ^ e := by
          apply Units.ext
          rw [hξu]
          simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
          exact he
        rw [hce]
        rw [show (ξu ^ e) ^ n = (ξu ^ n) ^ e by rw [← pow_mul, ← pow_mul, mul_comm]]
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers (ξu ^ n)) e
      exact Subgroup.mul_mem _ hcn (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) j)
    rw [Subgroup.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hmem
    · exact Subgroup.subset_closure (Set.mem_insert_iff.mpr (Or.inr rfl))
  refine le_antisymm ?_ ?_
  · exact key mu lam hmu hlam (IsomN.symm hIso)
  · exact key lam mu hlam hmu hIso

theorem solution : claim_13 := by
  intro F _ _ ξ hξ hgen p ℓ _ _ _ m t s u hm hcard hℓp hℓu hℓu1 lam hlam
  classical
  have hℓprime : ℓ.Prime := Fact.out
  have hpprime : p.Prime := Fact.out
  set N : ℕ := Fintype.card F - 1 with hN
  have hNpos : 0 < N := by
    rw [hN]
    exact Nat.sub_pos_of_lt Fintype.one_lt_card
  have hordξ : orderOf (Units.mk0 ξ hξ) = N := by
    rw [hN]
    exact orderOf_mk0_of_generates hξ hgen
  set n : ℕ := ℓ ^ t * p ^ s with hn_def
  have hnpos : 0 < n := by
    rw [hn_def]
    exact mul_pos (pow_pos hℓprime.pos _) (pow_pos hpprime.pos _)
  set w : ℕ := min t u with hw
  have hℓu' : ℓ ^ u ∣ p ^ m - 1 := by
    rw [← hcard, ← hN]
    exact hℓu
  have hℓu1' : ¬ ℓ ^ (u + 1) ∣ p ^ m - 1 := by
    rw [← hcard, ← hN]
    exact hℓu1
  have hdw : Nat.gcd n N = ℓ ^ w := by
    rw [hn_def, hw, hN, hcard]
    exact gcd_pow_mul_pow_eq hℓp hm hℓu' hℓu1'
  have hℓw_dvd_n : ℓ ^ w ∣ n := by
    rw [hn_def, hw]
    exact dvd_mul_of_dvd_left (pow_dvd_pow ℓ (min_le_left t u)) _
  have hℓw_dvd_N : ℓ ^ w ∣ N := by
    rw [← hdw]
    exact Nat.gcd_dvd_right n N
  set e0 : ℕ := N / ℓ ^ u with he0_def
  set ζ : F := ξ ^ e0 with hζ_def
  have hζ0 : ζ ≠ 0 := pow_ne_zero _ hξ
  have hζord : orderOf (Units.mk0 ζ hζ0) = ℓ ^ u := by
    show orderOf (Units.mk0 (ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) (pow_ne_zero _ hξ)) = ℓ ^ u
    exact orderOf_mk0_pow_div hξ hgen hℓu hℓprime.pos
  have hℓndvd_e0 : ¬ ℓ ∣ e0 := by
    intro hℓe
    apply hℓu1
    have h1 : ℓ ^ u ∣ N := by
      rw [hN]
      exact hℓu
    have h2 : e0 * ℓ ^ u = N := by
      rw [he0_def]
      exact Nat.div_mul_cancel h1
    obtain ⟨c, hc⟩ := hℓe
    have h3 : ℓ ^ (u + 1) ∣ N := by
      refine ⟨c, ?_⟩
      rw [pow_succ', ← h2, hc]
      ring
    rwa [hN] at h3
  have hcop : Nat.Coprime e0 (ℓ ^ w) := by
    have h1 : Nat.Coprime e0 ℓ := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd hℓprime).mpr hℓndvd_e0
    exact h1.pow_right w
  have isomN_of_closure : ∀ (x y : F) (hx : x ≠ 0) (hy : y ≠ 0),
      Subgroup.closure {Units.mk0 x hx, (Units.mk0 ξ hξ) ^ n} = Subgroup.closure {Units.mk0 y hy, (Units.mk0 ξ hξ) ^ n} →
      IsomN n x y := by
    intro x y hx hy hcl
    obtain ⟨k, a, hkpos, hkcop, ha, hEq, -⟩ := thm_ii_imp_iii' hξ hgen hnpos hx hy hcl
    exact IsomN.of_iii' hnpos hx hy hkcop a ha hEq
  obtain ⟨e, he⟩ := hgen lam hlam
  have hlam_unit : Units.mk0 lam hlam = (Units.mk0 ξ hξ) ^ e := by
    apply Units.ext
    rw [Units.val_mk0]
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
    exact he
  obtain ⟨j0, hj0le, hj0eq⟩ := (Nat.dvd_prime_pow hℓprime).mp
    (show Nat.gcd (Nat.gcd e n) (ℓ ^ w) ∣ ℓ ^ w from Nat.gcd_dvd_right _ _)
  have hcl_lam : Subgroup.closure {Units.mk0 lam hlam, (Units.mk0 ξ hξ) ^ n}
      = Subgroup.zpowers ((Units.mk0 ξ hξ) ^ ((ℓ ^ j0 : ℕ) : ℤ)) := by
    rw [hlam_unit, closure_mk0_pair_eq_zpowers hξ n _ e rfl]
    apply (Subgroup.zpowers_eq_zpowers_iff' (Units.mk0 ξ hξ) ((Nat.gcd e n : ℕ) : ℤ) ((ℓ ^ j0 : ℕ) : ℤ)).mpr
    rw [Int.gcd_natCast_natCast, Int.gcd_natCast_natCast, hordξ]
    have h1 : Nat.gcd (Nat.gcd e n) (ℓ ^ w) = Nat.gcd e (ℓ ^ w) := by
      rw [Nat.gcd_assoc, Nat.gcd_eq_right hℓw_dvd_n]
    rw [Nat.gcd_assoc, hdw, ← h1, hj0eq,
      Nat.gcd_eq_left (dvd_trans (pow_dvd_pow ℓ hj0le) hℓw_dvd_N)]
  have hcl_ζ : ∀ j : ℕ, j ≤ w → Subgroup.closure {Units.mk0 (ζ ^ (ℓ ^ j)) (pow_ne_zero _ hζ0), (Units.mk0 ξ hξ) ^ n}
      = Subgroup.zpowers ((Units.mk0 ξ hξ) ^ ((ℓ ^ j : ℕ) : ℤ)) := by
    intro j hj
    have h_unit : Units.mk0 (ζ ^ (ℓ ^ j)) (pow_ne_zero _ hζ0) = (Units.mk0 ξ hξ) ^ (ℓ ^ j * e0) := by
      apply Units.ext
      simp only [Units.val_mk0, Units.val_pow_eq_pow_val]
      rw [hζ_def, ← pow_mul, mul_comm]
    rw [h_unit, closure_mk0_pair_eq_zpowers hξ n _ (ℓ ^ j * e0) rfl]
    apply (Subgroup.zpowers_eq_zpowers_iff' (Units.mk0 ξ hξ) ((Nat.gcd (ℓ ^ j * e0) n : ℕ) : ℤ) ((ℓ ^ j : ℕ) : ℤ)).mpr
    rw [Int.gcd_natCast_natCast, Int.gcd_natCast_natCast, hordξ]
    have hc2 : Nat.Coprime e0 (ℓ ^ (w - j)) := hcop.coprime_dvd_right (pow_dvd_pow ℓ (Nat.sub_le w j))
    have hgcd : Nat.gcd (ℓ ^ j * e0) (ℓ ^ w) = ℓ ^ j := by
      have hwj : ℓ ^ w = ℓ ^ j * ℓ ^ (w - j) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hwj, Nat.gcd_mul_left, hc2.gcd_eq_one, mul_one]
    rw [Nat.gcd_assoc, hdw, hgcd,
      Nat.gcd_eq_left (dvd_trans (pow_dvd_pow ℓ hj) hℓw_dvd_N)]
  refine ⟨j0, ⟨hj0le, ?_⟩, ?_⟩
  · have h1 : Subgroup.closure {Units.mk0 lam hlam, (Units.mk0 ξ hξ) ^ n}
        = Subgroup.closure {Units.mk0 (ζ ^ (ℓ ^ j0)) (pow_ne_zero _ hζ0), (Units.mk0 ξ hξ) ^ n} := by
      rw [hcl_lam, hcl_ζ j0 hj0le]
    exact isomN_of_closure lam (ζ ^ (ℓ ^ j0)) hlam (pow_ne_zero _ hζ0) h1
  · intro j hj
    obtain ⟨hjw, hjiso⟩ := hj
    have h1 := claim4_aux F ξ hξ hgen n hnpos lam (ζ ^ (ℓ ^ j)) hlam (pow_ne_zero _ hζ0) hjiso
    rw [hcl_lam, hcl_ζ j hjw] at h1
    have h2 := (Subgroup.zpowers_eq_zpowers_iff' (Units.mk0 ξ hξ) ((ℓ ^ j0 : ℕ) : ℤ) ((ℓ ^ j : ℕ) : ℤ)).mp h1
    rw [Int.gcd_natCast_natCast, Int.gcd_natCast_natCast, hordξ,
      Nat.gcd_eq_left (dvd_trans (pow_dvd_pow ℓ hj0le) hℓw_dvd_N),
      Nat.gcd_eq_left (dvd_trans (pow_dvd_pow ℓ hjw) hℓw_dvd_N)] at h2
    exact (Nat.pow_right_injective hℓprime.two_le h2).symm

end Sub.S7356
