import Mathlib

set_option autoImplicit false

namespace Audit.A2515s1

noncomputable def frobeniusEulerNumber (n : ℕ) (u : ℂ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => (1 - u) / (Complex.exp t - u)) 0
noncomputable def frobeniusEulerNumberOfOrder (N n : ℕ) (u : ℂ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => ((1 - u) / (Complex.exp t - u)) ^ N) 0
noncomputable def innerFrobeniusSum (N k n : ℕ) (u : ℂ) : ℂ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 1) → Fin (N + 1) => (∑ i, (l i).val = N) ∧ ∀ i, (l i).val ≠ 0), frobeniusEulerNumber (n + k) u / ∏ i, ((l i).val : ℂ)
def claim_1 : Prop :=
  ∀ N : ℕ, N ≠ 0 → ∀ n : ℕ, ∀ u : ℂ, u ≠ 1 → u ≠ 0 →
    frobeniusEulerNumberOfOrder N n u =
      (N : ℂ) * ((1 - u) / u) ^ (N - 1) *
        ∑ k ∈ Finset.range N, (1 / (Nat.factorial (k + 1) : ℂ)) * innerFrobeniusSum N k n u

end Audit.A2515s1
