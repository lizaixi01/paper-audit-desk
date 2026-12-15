import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2515s3

noncomputable def Ffun (u : ℂ) : ℂ → ℂ :=
  fun t => 1 / (Complex.exp t - u)

noncomputable def innerSum (N k : ℕ) : ℂ :=
  ∑ l ∈ (Fintype.piFinset (fun _ : Fin (k + 1) => Finset.range (N + 1))).filter (fun l => (∑ i, l i) = N ∧ ∀ i, 1 ≤ l i), 1 / ∏ i, (l i : ℂ)

def claim_1 : Prop :=
  ∀ u : ℂ, u ≠ 1 → ∀ N : ℕ, 1 ≤ N → ∀ t : ℂ, Complex.exp t - u ≠ 0 →
    (Ffun u t) ^ N =
      (N : ℂ) / u ^ (N - 1) *
        ∑ k ∈ Finset.range N, (1 / (Nat.factorial (k + 1) : ℂ)) * innerSum N k * iteratedDeriv k (Ffun u) t

end Audit.A2515s3
