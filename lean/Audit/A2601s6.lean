import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2601s6

def claim_1 : Prop :=
  ∃ ε : ℕ → ℝ,
    Filter.Tendsto ε Filter.atTop (nhds (0 : ℝ)) ∧
      ∀ D : ℕ, ∀ b : Fin D → ℕ,
        Function.Injective b →
        (∀ i : Fin D, 0 < b i) →
        ((Finset.prod (Finset.univ : Finset (Fin D)) (fun i => b i ^ Nat.totient (b i)) : ℕ) : ℝ) ≥
          Real.exp
            (((1 / 2 : ℝ) * (riemannZeta 6 / (riemannZeta 2 * riemannZeta 3)).re + ε D) *
              (D : ℝ) ^ 2 * Real.log (D : ℝ))

end Audit.A2601s6
