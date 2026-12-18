import Mathlib
import Audit.A5956

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7353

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

theorem solution : claim_7 := by
  intro F _ _ ξ hξ hgen n hn lam hlam hIso
  classical
  set ξu : Fˣ := Units.mk0 ξ hξ with hξu
  have hmk01 : Units.mk0 (1 : F) one_ne_zero = 1 := by
    apply Units.ext
    simp
  have hcl : Subgroup.closure {Units.mk0 (1 : F) one_ne_zero, ξu ^ n} = Subgroup.zpowers (ξu ^ n) := by
    rw [hmk01, Subgroup.closure_insert_one, Subgroup.zpowers_eq_closure]
  have hceq : Subgroup.closure {Units.mk0 (1 : F) one_ne_zero, ξu ^ n}
      = Subgroup.closure {Units.mk0 lam hlam, ξu ^ n} :=
    claim4_aux F ξ hξ hgen n hn 1 lam one_ne_zero hlam (IsomN.symm hIso)
  have hmem : Units.mk0 lam hlam ∈ Subgroup.zpowers (ξu ^ n) := by
    rw [← hcl, hceq]
    exact Subgroup.subset_closure (Set.mem_insert_iff.mpr (Or.inl rfl))
  obtain ⟨i, hi⟩ := exists_nat_pow_eq_of_mem_zpowers hmem
  have hcoe : (ξ ^ n) ^ i = lam := by
    have h := congrArg (fun u : Fˣ => (u : F)) hi
    simpa [hξu, Units.val_pow_eq_pow_val] using h
  refine ⟨(ξ ^ i)⁻¹, inv_ne_zero (pow_ne_zero i hξ), ?_⟩
  have hn_eq : (ξ ^ i) ^ n = (ξ ^ n) ^ i := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [← hcoe, ← hn_eq, inv_pow, inv_mul_cancel₀ (pow_ne_zero n (pow_ne_zero i hξ))]

end Sub.S7353
