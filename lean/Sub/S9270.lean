import Audit.A5956

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9270

theorem neg41 (F : Type) [Field F] [Fintype F] (h4 : 4 ∣ Fintype.card F - 1) :
    ∃ x : F, x ^ 2 = -1 := by
  have hs : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by omega)
  obtain ⟨x, hx⟩ := hs
  exact ⟨x, by rw [pow_two]; exact hx.symm⟩

open Polynomial AdjoinRoot

theorem pow41 {F : Type} [Field F] (a : F) (hneg : ∃ x : F, x ^ 2 = -1)
    (ha : Irreducible (X ^ 2 - C a)) (n : ℕ) :
    Irreducible (X ^ (2 ^ n) - C a) := by
  obtain ⟨x, hx⟩ := hneg
  induction n with
  | zero => simpa only [pow_zero, pow_one] using irreducible_X_sub_C a
  | succ n ih =>
    rw [pow_succ' (2 : ℕ) n]
    apply irreducible_X_pow_mul_sub_C ih
    have := Fact.mk ih
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    intro b hb
    have hn : (2 : ℕ) ^ n ≠ 0 := pow_ne_zero _ (by decide)
    have hnorm : (Algebra.norm F b) ^ 2 = (-1 : F) ^ (2 ^ n) * -a := by
      rw [← map_pow, hb]
      -- Norm computation via the power basis, following Mathlib.FieldTheory.KummerExtension.
      rw [← AdjoinRoot.powerBasis_gen (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) a),
        Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
        minpoly_powerBasis_gen_of_monic (monic_X_pow_sub_C a hn),
        coeff_sub, coeff_X_pow, ite_eq_right hn.symm]
      simp
    cases n with
    | zero =>
      apply pow_ne_of_irreducible_X_pow_sub_C ha (dvd_refl 2) Nat.prime_two.ne_one
        (Algebra.norm F b)
      simpa using hnorm
    | succ k =>
      have he : Even ((2 : ℕ) ^ (k + 1)) := by
        rw [pow_succ, mul_two]
        exact ⟨_, rfl⟩
      apply pow_ne_of_irreducible_X_pow_sub_C ha (dvd_refl 2) Nat.prime_two.ne_one
        (x * Algebra.norm F b)
      rw [mul_pow, hx, hnorm, he.neg_one_pow, one_mul, neg_one_mul, neg_neg]

theorem prove_claim_17 : Audit.A5956.claim_17 := by
  intro F _ _ ξ hξ hgen p ℓ _ _ _ m t s u j hlp hu hu1 hju hjt s' k hk a ha hgood i hi
  by_cases h : ℓ ≠ 2 ∨ t - j = 1
  · exact Audit.A5956.prove_claim_16 F ξ hξ hgen p ℓ m t s u j hlp hu hu1 hju hjt s' k hk a ha h i hi
  push Not at h
  obtain ⟨rfl2, hd⟩ := h
  subst ℓ
  have h2 : 2 ∣ Fintype.card F - 1 :=
    dvd_trans (dvd_pow_self 2 (show u ≠ 0 by omega)) hu
  have h4 : 4 ∣ Fintype.card F - 1 := by
    by_contra hn
    exact hgood ⟨rfl, by omega, h2, hn⟩
  have hcop : Nat.Coprime k (2 ^ (j+1) * p ^ s) :=
    hk.of_dvd_right (Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega)) dvd_rfl)
  have hbase := Audit.A5956.prove_claim_16 F ξ hξ hgen p 2 m (j+1) s u j hlp hu hu1 hju
    (by omega) s' k hcop (a ^ (2 ^ (t-j-1))) (pow_ne_zero _ ha) (Or.inr (by omega)) i hi
  rw [show j+1-j = 1 by omega, pow_one, ← pow_mul,
    ← pow_succ, show t-j-1+1 = t-j by omega] at hbase
  exact pow41 _ (neg41 F h4) hbase (t-j)

end Sub.S9270
