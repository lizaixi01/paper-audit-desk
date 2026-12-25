import Mathlib
import Audit.A3505

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9717

open Audit.A3505 Polynomial AdjoinRoot
private lemma o4irr {K : Type} [Field K] (n : ℕ) {a : K} (h : IsSquare (-1 : K))
    (ha : ∀ b : K, b ^ 2 ≠ a) : Irreducible (X ^ (2 ^ n) - C a) := by
  induction n generalizing K a with
  | zero => simpa using irreducible_X_sub_C a
  | succ n ih =>
    rw [pow_succ]
    have irred := irreducible_X_pow_sub_C_of_prime Nat.prime_two ha
    apply irreducible_X_pow_mul_sub_C irred
    have := Fact.mk irred
    obtain ⟨u,hu⟩ := h
    apply ih
    · refine ⟨algebraMap K _ u, ?_⟩
      rw [← map_mul, ← hu, map_neg, map_one]
    intro b hb
    apply ha (u * Algebra.norm K b)
    rw [mul_pow, ← map_pow, hb, sq u, ← hu,
      ← AdjoinRoot.powerBasis_gen (X_pow_sub_C_ne_zero (by decide : 0 < 2) a),
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
      minpoly_powerBasis_gen_of_monic (monic_X_pow_sub_C a (by decide : 2 ≠ 0)),
      coeff_sub, coeff_X_pow]
    simp

theorem solution : Audit.A3505.claim_17 := by
  intro F _ _ ξ hξ hgen p ℓ _ _ _ m t s u j hℓp hℓu hℓu1 hju hjt s' k hkcop a ha hnot i _
  have hp : ℓ.Prime := Fact.out
  have hord := orderOf_mk0_pow_div hξ hgen hℓu hp.pos
  by_cases hc : ℓ ≠ 2 ∨ t - j = 1
  · exact irreducible_X_pow_sub_C_beta hℓp hℓu1 hju hjt (pow_ne_zero _ hξ) hord hkcop ha hc i
  push Not at hc
  obtain ⟨rfl, hn⟩ := hc
  have hs : IsSquare (-1 : F) := by
    apply FiniteField.isSquare_neg_one_iff.mpr
    intro he
    exact hnot ⟨rfl, by omega, by omega, by omega⟩
  apply o4irr _ hs
  have hk : Nat.Coprime k (2 ^ (j+1) * p ^ s) :=
    hkcop.of_dvd_right (Nat.mul_dvd_mul (pow_dvd_pow 2 hjt) dvd_rfl)
  have h := irreducible_X_pow_sub_C_beta (m := m) (s' := s') hℓp hℓu1 hju
    (Nat.lt_succ_self j) (pow_ne_zero _ hξ) hord hk (pow_ne_zero (2 ^ (t-j-1)) ha)
    (Or.inr (by omega)) i
  rw [show j + 1 - j = 1 by omega, pow_one, ← pow_mul, ← pow_succ,
    Nat.sub_add_cancel (show 1 ≤ t - j by omega)] at h
  exact (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mp h

end Sub.S9717
