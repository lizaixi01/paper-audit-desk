import Mathlib

set_option autoImplicit false

namespace Audit.A2490s1

noncomputable def iterD : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f, x => f x
  | n + 1, f, x => iterD n (deriv f) x

noncomputable def hNum (n : ℕ) (u : ℂ) : ℂ :=
  iterD n (fun t : ℂ => (1 - u) / (Complex.exp t - u)) 0

noncomputable def hNumOrd (N n : ℕ) (u : ℂ) : ℂ :=
  iterD n (fun t : ℂ => ((1 - u) / (Complex.exp t - u)) ^ N) 0

def claim_1 : Prop :=
  ∀ (N n : ℕ) (u : ℂ), u ≠ 1 →
    hNumOrd N n u =
      (N : ℂ) * ((1 - u) / u) ^ (N - 1) *
        ∑ k ∈ Finset.range N,
          (1 / (Nat.factorial (k + 1) : ℂ)) *
            ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 1) → Fin (N + 1) =>
              (∑ i, (l i).val = N) ∧ ∀ i, l i ≠ 0),
              hNum (n + k) u / ∏ i, ((l i).val : ℂ)

end Audit.A2490s1
