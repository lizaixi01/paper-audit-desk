import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3919s7

noncomputable def ouimetRatio
    (m n : ℕ) (α : Fin m → ℝ) (β : Fin n → ℝ) (lam : Fin m → Fin n → ℝ)
    (t : ℝ) : ℝ :=
  (∏ i : Fin m, Real.Gamma (α i * t + 1)) *
    (∏ j : Fin n, Real.Gamma (β j * t + 1)) /
    (∏ i : Fin m, ∏ j : Fin n, Real.Gamma (lam i j * t + 1))

noncomputable def logCompleteMonoOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ x ∈ I, 0 < f x) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ x ∈ I,
      0 ≤ (-1 : ℝ) ^ k * iteratedDerivWithin k (fun y => Real.log (f y)) I x

def claim_1 : Prop :=
  ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
    ∀ (α : Fin m → ℝ) (β : Fin n → ℝ) (lam : Fin m → Fin n → ℝ),
    (∀ i : Fin m, 0 < α i ∧ α i ≤ 1) →
    (∀ j : Fin n, 0 < β j ∧ β j ≤ 1) →
    (∀ i : Fin m, ∀ j : Fin n, 0 < lam i j ∧ lam i j ≤ 1) →
    (∀ i : Fin m, ∑ j : Fin n, lam i j = α i) →
    (∀ j : Fin n, ∑ i : Fin m, lam i j = β j) →
    ∑ i : Fin m, α i = ∑ j : Fin n, β j →
    ∑ j : Fin n, β j = ∑ i : Fin m, ∑ j : Fin n, lam i j →
    (∑ i : Fin m, ∑ j : Fin n, lam i j) = ∑ j : Fin n, ∑ i : Fin m, lam i j →
    (∑ j : Fin n, ∑ i : Fin m, lam i j) ≤ 1 →
    logCompleteMonoOn (ouimetRatio m n α β lam) (Set.Ioi 0)

end Audit.A3919s7
