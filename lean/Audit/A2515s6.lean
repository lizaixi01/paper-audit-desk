import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2515s6

noncomputable def frobEulerNum (n : ℕ) (u : ℂ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => (1 - u) / (Complex.exp t - u)) 0

noncomputable def frobEulerPolyOrder (N n : ℕ) (x u : ℂ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => ((1 - u) / (Complex.exp t - u)) ^ N * Complex.exp (x * t)) 0

noncomputable def tupleCoeffSum (k N : ℕ) : ℂ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 1) → Fin (N + 1) => (∑ i, (l i).val) = N ∧ ∀ i, 0 < (l i).val),
    ∏ i, ((l i).val : ℂ)⁻¹

def claim_1 : Prop :=
  ∀ (N n : ℕ) (u x : ℂ), 0 < N → u ≠ 1 →
    frobEulerPolyOrder N n x u =
      (N : ℂ) * ((1 - u) / u) ^ (N - 1) *
        ∑ k ∈ Finset.range N,
          ((Nat.factorial (k + 1) : ℂ))⁻¹ * tupleCoeffSum k N *
            ∑ m ∈ Finset.range (n + 1),
              (Nat.choose n m : ℂ) * frobEulerNum (m + k) u * x ^ (n - m)

end Audit.A2515s6
