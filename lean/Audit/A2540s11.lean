import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2540s11

noncomputable def epsk (k : ℕ) : ℝ := 1 / ((2 : ℝ) ^ k * (Nat.factorial (k + 4) : ℝ))
def deltaNat (m : ℕ) (h : Fin m → ℤ) : ℕ :=
  ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, Int.natAbs (h i - h j)
noncomputable def expectTau (τ : ℤ → ℝ) (q : ℝ) (N : ℕ) : ℝ :=
  (1 / (2 * (N : ℝ))) *
    ∑ n ∈ Finset.filter (fun n : ℤ => n ≠ 0) (Finset.Icc (-(N : ℤ)) (N : ℤ)), (τ n) ^ q
def claim_1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∃ Cprod : ℝ, 0 ≤ Cprod ∧
      ∃ τ : ℤ → ℝ,
        (∀ n : ℤ, 0 ≤ τ n) ∧
        (∀ n : ℤ, n ≠ 0 → 1 ≤ τ n) ∧
        (∀ q : ℝ, 0 < q →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → expectTau τ q N ≤ C) ∧
        ∀ k N : ℕ, 0 < N →
          ∀ h : Fin m → ℤ, Function.Injective h →
            (∀ i : Fin m,
              epsk k * (N : ℝ) ≤ (h i : ℝ) ∧ (h i : ℝ) ≤ 2 * epsk k * (N : ℝ)) →
            (∏ p ∈ Nat.primeFactors (deltaNat m h),
              (1 + Cprod * (p : ℝ) ^ (-(1 / 2 : ℝ)))) ≤
              ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, τ (h i - h j)

end Audit.A2540s11
