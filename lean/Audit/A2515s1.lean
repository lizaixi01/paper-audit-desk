import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2515s1

noncomputable def frobeniusEulerNumber (u : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => (1 - u) / (Complex.exp t - u)) 0

noncomputable def frobeniusEulerNumberOrder (N : ℕ) (u : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => ((1 - u) / (Complex.exp t - u)) ^ N) 0

noncomputable def frobeniusEulerInnerSum (N k n : ℕ) (u : ℂ) : ℂ :=
  ∑ l ∈ Finset.filter (fun l : Fin (k + 1) → ℕ => ∑ i, l i = N)
      (Fintype.piFinset fun _ : Fin (k + 1) => Finset.Icc 1 N),
    frobeniusEulerNumber u (n + k) / (∏ i, (l i : ℂ))

def claim_1 : Prop :=
  ∀ (u : ℂ), u ≠ 1 →
  ∀ (N : ℕ), 1 ≤ N →
  ∀ (n : ℕ),
    frobeniusEulerNumberOrder N u n =
      (N : ℂ) * ((1 - u) / u) ^ (N - 1) *
        ∑ k ∈ Finset.range N,
          (1 / ((Nat.factorial (k + 1) : ℂ))) * frobeniusEulerInnerSum N k n u

end Audit.A2515s1
