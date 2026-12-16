import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3919s7

noncomputable def ouimetG (m n : ℕ) (α : Fin m → ℝ) (β : Fin n → ℝ)
    (lam : Fin m → Fin n → ℝ) (t : ℝ) : ℝ :=
  ((∏ i : Fin m, Real.Gamma (α i * t + 1)) * (∏ j : Fin n, Real.Gamma (β j * t + 1))) /
    (∏ i : Fin m, ∏ j : Fin n, Real.Gamma (lam i j * t + 1))

def logCompleteMonotonePos (f : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → 0 < f t) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, 0 < t →
      0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k (fun s : ℝ => Real.log (f s)) t

def claim_1 : Prop :=
  ∀ (m n : ℕ) (α : Fin m → ℝ) (β : Fin n → ℝ) (lam : Fin m → Fin n → ℝ),
    (∀ i : Fin m, 0 < α i ∧ α i ≤ 1) →
    (∀ j : Fin n, 0 < β j ∧ β j ≤ 1) →
    (∀ i : Fin m, ∀ j : Fin n, 0 < lam i j ∧ lam i j ≤ 1) →
    (∀ i : Fin m, ∑ j : Fin n, lam i j = α i) →
    (∀ j : Fin n, ∑ i : Fin m, lam i j = β j) →
    (∑ i : Fin m, α i = ∑ j : Fin n, β j) →
    (∑ j : Fin n, β j = ∑ i : Fin m, ∑ j : Fin n, lam i j) →
    (∑ i : Fin m, ∑ j : Fin n, lam i j = ∑ j : Fin n, ∑ i : Fin m, lam i j) →
    (∑ j : Fin n, ∑ i : Fin m, lam i j ≤ 1) →
    logCompleteMonotonePos (ouimetG m n α β lam)

end Audit.A3919s7
