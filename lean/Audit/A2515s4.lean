import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2515s4

noncomputable def FEF (u : ℂ) (t : ℂ) : ℂ :=
  (Complex.exp t - u)⁻¹

noncomputable def FEder (u : ℂ) (k : ℕ) (t : ℂ) : ℂ :=
  iteratedDeriv k (FEF u) t

noncomputable def FEderX (u : ℂ) (k : ℕ) (t x : ℂ) : ℂ :=
  FEder u k t * Complex.exp (t * x)

noncomputable def innerSum (N k : ℕ) : ℂ :=
  ∑ l : Fin (k + 1) → Fin (N + 1),
    if (∑ i, (l i : ℕ)) = N ∧ (∀ i, 0 < (l i : ℕ)) then
      (∏ i, ((l i : ℕ) : ℂ))⁻¹
    else 0

noncomputable def claim_1 : Prop :=
  ∀ u : ℂ, u ≠ 1 →
  ∀ N : ℕ, 1 ≤ N →
  ∀ t x : ℂ, Complex.exp t - u ≠ 0 →
    Complex.exp (t * x) / (Complex.exp t - u) = (FEF u t) * Complex.exp (t * x) ∧
    (FEF u t) ^ N * Complex.exp (t * x) =
      (N : ℂ) / u ^ (N - 1) *
        ∑ k ∈ Finset.range (N + 1),
          ((Nat.factorial (k + 1) : ℕ) : ℂ)⁻¹ * innerSum N k * FEderX u k t x

end Audit.A2515s4
