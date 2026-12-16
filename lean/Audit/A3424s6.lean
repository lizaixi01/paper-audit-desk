import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s6

noncomputable def delta2 (q m : ℕ) : ℕ :=
  (q - 1) * q ^ (m - 1) - 1 - q ^ ((m - 1) / 2)

noncomputable def quadChar {R : Type*} [Field R] [Fintype R] (x : R) : ℂ := by
  classical
  exact if x = 0 then 0 else if IsSquare x then 1 else -1

noncomputable def bchWord
    (q m : ℕ) (K F : Type*) [Field K] [Field F] [Fintype K] [Fintype F]
    [Algebra F K] (a b : K) : K → F :=
  fun x => Algebra.trace F K (a * x ^ (1 + q ^ ((m - 1) / 2 + 1)) + b * x)

noncomputable def bchWeight
    (q m : ℕ) (K F : Type*) [Field K] [Field F] [Fintype K] [Fintype F]
    [Algebra F K] (a b : K) : ℕ := by
  classical
  exact Finset.card (Finset.univ.filter (fun x : K => x ≠ 0 ∧ bchWord q m K F a b x ≠ 0))

noncomputable def claim_1 : Prop :=
  ∀ (q m : ℕ) (K F : Type*) [Field K] [Field F] [Fintype K] [Fintype F]
    [Algebra F K],
    q.Prime →
    q % 2 = 1 →
    4 ≤ m →
    Fintype.card F = q →
    Fintype.card K = q ^ m →
    (Odd m →
      (∀ a b : K,
        bchWeight q m K F a b = delta2 q m + 1 ↔
        ∃ x0 : K,
          (a ^ (q ^ ((m + 1) / 2)) * x0 ^ q + a * x0 +
              b ^ (q ^ ((m + 1) / 2)) = 0) ∧
          (∀ y : K,
            a ^ (q ^ ((m + 1) / 2)) * y ^ q + a * y +
                b ^ (q ^ ((m + 1) / 2)) = 0 → y = x0) ∧
          a ≠ 0 ∧ b ≠ 0 ∧
          ((q % 4 = 1 →
            quadChar (-a) *
              quadChar (Algebra.trace F K (a * x0 ^ (1 + q ^ ((m + 1) / 2)))) = 1) ∧
           (q % 4 = 3 →
            Complex.I ^ (3 * m + 1) * quadChar (-a) *
              quadChar (Algebra.trace F K (a * x0 ^ (1 + q ^ ((m + 1) / 2)))) = 1)))) ∧
    (Even m →
      (∀ a b : K,
        bchWeight q m K F a b = delta2 q m + 1 ↔
        a ^ (q ^ (m / 2)) + a ≠ 0 ∧ b ≠ 0 ∧
        Algebra.trace F K
          (a * b ^ (1 + q ^ (m / 2)) / (a ^ (q ^ (m / 2)) + a) ^ 2) ≠ 0))

end Audit.A3424s6
