import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s11

noncomputable def charVal (N : ℕ) [NeZero N] (k n : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) * (n.val : ℝ) / (N : ℝ)))

noncomputable def bohrSize (N : ℕ) [NeZero N] (Γ : Finset (ZMod N)) (ρ : ZMod N → ℝ) : ℕ :=
  (Finset.univ.filter (fun n : ZMod N => ∀ k ∈ Γ, ‖charVal N k n - 1‖ < ρ k)).card

noncomputable def bohrRegular (N : ℕ) [NeZero N] (d : ℕ) (Γ : Finset (ZMod N)) (ρ : ZMod N → ℝ) : Prop :=
  ∀ κ : ℝ, abs κ ≤ 1 / (64 * (d : ℝ)) →
    |((bohrSize N Γ (fun k => ρ k * (1 + κ)) : ℝ) - (bohrSize N Γ ρ : ℝ))| ≤
      64 * (d : ℝ) * abs κ * (bohrSize N Γ ρ : ℝ)

def claim_1 : Prop :=
  ∀ (N : ℕ) [Fact (Nat.Prime N)]
    (Γ : Finset (ZMod N))
    (ρ : ZMod N → ℝ)
    (hρ : ∀ k ∈ Γ, 0 ≤ ρ k ∧ ρ k ≤ 2),
    ∃ ell : ℝ, (1 : ℝ) / 2 ≤ ell ∧ ell ≤ 1 ∧
      bohrRegular N Γ.card Γ (fun k => ell * ρ k)

end Audit.A3491s11
