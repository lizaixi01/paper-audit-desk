import Mathlib

set_option autoImplicit false

namespace Audit.A2515s4

noncomputable def feF (u : ℂ) : ℂ → ℂ := fun t => 1 / (Complex.exp t - u)

noncomputable def feDeriv (u : ℂ) (k : ℕ) (t : ℂ) : ℂ := iteratedDeriv k (feF u) t

noncomputable def feDerivX (u : ℂ) (k : ℕ) (t x : ℂ) : ℂ :=
  feDeriv u k t * Complex.exp (t * x)

noncomputable def fePow (u : ℂ) (N : ℕ) (t x : ℂ) : ℂ :=
  (feF u t) ^ N * Complex.exp (t * x)

noncomputable def feComp (k N : ℕ) : ℂ :=
  ∑ l : Fin (k + 1) → Fin (N + 1),
    if (∀ i, (l i).val ≠ 0) ∧ (∑ i, (l i).val) = N then
      ∏ i, ((l i).val : ℂ)⁻¹
    else 0

def claim_1 : Prop :=
  ∀ (u : ℂ), u ≠ 1 → u ≠ 0 →
    ∀ (N : ℕ), 0 < N →
      ∀ (t x : ℂ), Complex.exp t - u ≠ 0 →
        fePow u N t x =
          (N : ℂ) / u ^ (N - 1) *
            ∑ k ∈ Finset.range (N + 1),
              (Nat.factorial (k + 1) : ℂ)⁻¹ * feComp k N * feDerivX u k t x

end Audit.A2515s4
