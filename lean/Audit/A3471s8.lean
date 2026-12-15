import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s8

noncomputable def pNorm (d : ℕ) (p : ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ i, |x i| ^ p) ^ (1 / p)

noncomputable def linFunClass (d : ℕ) (q a : ℝ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | ∃ w : Fin d → ℝ, pNorm d q w ≤ a ∧ f = fun x => ∑ i, w i * x i}

noncomputable def coverNumInfty (d : ℕ) (p b : ℝ)
    (F : Set ((Fin d → ℝ) → ℝ)) (γ : ℝ) (n : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ x : Fin n → (Fin d → ℝ), (∀ i, pNorm d p (x i) ≤ b) →
    ∃ v : Fin N → (Fin n → ℝ), ∀ f ∈ F, ∃ j, ∀ i, |f (x i) - v j i| ≤ γ}

def claim_1 : Prop :=
  ∀ (d n : ℕ) (p q a b γ : ℝ),
    2 ≤ p → 1 / p + 1 / q = 1 → 0 < γ →
    Real.logb 2 (coverNumInfty d p b (linFunClass d q a) γ n : ℝ) ≤
      36 * (p - 1) * (a ^ 2 * b ^ 2 / γ ^ 2) *
        Real.logb 2 (2 * (Nat.ceil (4 * a * b / γ + 2) : ℝ) + 1)

end Audit.A3471s8
