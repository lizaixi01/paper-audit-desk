import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s21

noncomputable def cyclicCode (F K : Type*) [Field F] [Field K] [Algebra F K]
    [Fintype K] (n N : ℕ) (θ : K) : Finset (Fin n → F) := by
  classical
  exact Finset.univ.image fun β : K => fun j : Fin n =>
    Algebra.trace F K (β * θ ^ (j : ℕ))

noncomputable def hammingWeight {F : Type*} [Field F] {n : ℕ}
    (c : Fin n → F) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => c j ≠ 0).card

noncomputable def weightEnumerator {F : Type*} [Field F] {n : ℕ}
    (C : Finset (Fin n → F)) : Polynomial ℂ := by
  classical
  exact ∑ c ∈ C, Polynomial.X ^ hammingWeight c

noncomputable def distributionTerm (a e : ℝ) : Polynomial ℂ :=
  Polynomial.C (a : ℂ) * Polynomial.X ^ Int.toNat ⌊e⌋

noncomputable def claim_1 : Prop :=
  ∀ (p s m N : ℕ), p.Prime → 0 < s → 0 < m →
    ∀ (F K : Type*) [Field F] [Field K] [Algebra F K]
      [Fintype F] [Fintype K],
      Fintype.card F = p ^ s → Fintype.card K = (p ^ s) ^ m →
      1 < N → N ∣ (p ^ s) ^ m - 1 →
      ∀ (α : K), orderOf α = (p ^ s) ^ m - 1 →
      let q := p ^ s
      let r := q ^ m
      let θ := α ^ N
      let C := cyclicCode F K ((r - 1) / N) N θ
      let N1 := Nat.gcd ((r - 1) / (q - 1)) N
      ((N1 = 4 ∧ p % 4 = 1) →
        (∀ u v : ℤ,
          ((p ^ s) ^ (m / 2) : ℝ) = (u : ℝ) ^ 2 + 4 * (v : ℝ) ^ 2 →
          u % 4 = 1 → Nat.Coprime u.natAbs p →
          weightEnumerator C =
            Polynomial.C 1 +
            distributionTerm (((r - 1 : ℕ) : ℝ) / 4)
              (((q - 1 : ℕ) : ℝ) *
                ((r : ℝ) + Real.sqrt r + 2 * (u : ℝ) *
                  Real.sqrt (Real.sqrt r)) / (N * q)) +
            distributionTerm (((r - 1 : ℕ) : ℝ) / 4)
              (((q - 1 : ℕ) : ℝ) *
                ((r : ℝ) + Real.sqrt r - 2 * (u : ℝ) *
                  Real.sqrt (Real.sqrt r)) / (N * q)) +
            distributionTerm (((r - 1 : ℕ) : ℝ) / 4)
              (((q - 1 : ℕ) : ℝ) *
                ((r : ℝ) - Real.sqrt r + 4 * (v : ℝ) *
                  Real.sqrt (Real.sqrt r)) / (N * q)) +
            distributionTerm (((r - 1 : ℕ) : ℝ) / 4)
              (((q - 1 : ℕ) : ℝ) *
                ((r : ℝ) - Real.sqrt r - 4 * (v : ℝ) *
                  Real.sqrt (Real.sqrt r)) / (N * q)))) ∧
      ((N1 = 4 ∧ p % 4 = 3) →
        (weightEnumerator C =
          Polynomial.C 1 +
          distributionTerm (3 * ((r - 1 : ℕ) : ℝ) / 4)
            (((q - 1 : ℕ) : ℝ) *
              ((r : ℝ) - Real.sqrt r) / (N * q)) +
          distributionTerm (((r - 1 : ℕ) : ℝ) / 4)
            (((q - 1 : ℕ) : ℝ) *
              ((r : ℝ) + 3 * Real.sqrt r) / (N * q))))

end Audit.A3443s21
