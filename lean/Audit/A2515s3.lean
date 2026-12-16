import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2515s3

noncomputable def FrobeniusEulerF (u t : ℂ) : ℂ := (Complex.exp t - u)⁻¹

noncomputable def innerCoeff (N k : ℕ) : ℂ :=
  ∑ f ∈ Finset.univ.filter (fun f : Fin (k + 1) → Fin (N + 1) =>
      (∑ i, (f i).1) = N ∧ ∀ i, 1 ≤ (f i).1),
    ∏ i, ((f i).1 : ℂ)⁻¹

def claim_1 : Prop :=
  ∀ u : ℂ, u ≠ 1 → ∀ N : ℕ, 1 ≤ N → ∀ t : ℂ, Complex.exp t ≠ u →
    (FrobeniusEulerF u t) ^ N =
      (N : ℂ) / u ^ (N - 1) *
        ∑ k ∈ Finset.range N,
          ((Nat.factorial (k + 1) : ℂ)⁻¹ * innerCoeff N k) *
            iteratedDeriv k (FrobeniusEulerF u) t

end Audit.A2515s3
