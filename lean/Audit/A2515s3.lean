import Mathlib

set_option autoImplicit false

namespace Audit.A2515s3

noncomputable def compCoeff (N k : ℕ) : ℂ :=
  ∑ l ∈ Finset.filter (fun l : Fin (k + 1) → Fin (N + 1) => (∑ i, (l i).val) = N ∧ ∀ i, (l i).val ≠ 0) Finset.univ,
    1 / ∏ i, ((l i).val : ℂ)

noncomputable def FEF (u t : ℂ) : ℂ :=
  1 / (Complex.exp t - u)

noncomputable def claim_1 : Prop :=
  ∀ u : ℂ, u ≠ 1 → ∀ N : ℕ, 0 < N → ∀ t : ℂ, Complex.exp t - u ≠ 0 →
    (FEF u t) ^ N =
      ((N : ℂ) / u ^ (N - 1)) *
        ∑ k ∈ Finset.range N,
          (1 / (((k + 1).factorial : ℕ) : ℂ)) * compCoeff N k *
            iteratedDeriv k (FEF u) t

end Audit.A2515s3
