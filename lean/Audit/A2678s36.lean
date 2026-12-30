import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2678s36

noncomputable def mixedRootBound (ε : ℝ) : ℝ :=
  (1 + Real.sqrt ε) ^ 2

noncomputable def genBinom (z : ℝ) (k : ℕ) : ℝ :=
  (Finset.prod (Finset.range k) (fun i => z - (i : ℝ))) / (Nat.factorial k : ℝ)

noncomputable def assocLaguerre (n : ℕ) (α : ℝ) : Polynomial ℝ :=
  Finset.sum (Finset.range (n + 1)) (fun j =>
    Polynomial.C ((-1 : ℝ) ^ j * genBinom ((n : ℝ) + α) (n - j) / (Nat.factorial j : ℝ)) *
      Polynomial.X ^ j)

noncomputable def scaledLaguerre (d m : ℕ) : Polynomial ℝ :=
  Polynomial.comp (assocLaguerre d ((m : ℝ) - (d : ℝ))) (Polynomial.C (m : ℝ) * Polynomial.X)

noncomputable def largestRoot (p : Polynomial ℝ) : ℝ :=
  sSup {x : ℝ | Polynomial.eval x p = 0}

def claim_1 : Prop :=
  ∀ d₀ m₀ : ℕ, 0 < d₀ → 0 < m₀ →
    ∀ δ : ℝ, 0 < δ →
      ∃ N : ℕ, ∀ d m : ℕ, N ≤ d → 0 < d → 0 < m →
        (d : ℝ) / (m : ℝ) = (d₀ : ℝ) / (m₀ : ℝ) →
        |mixedRootBound ((d : ℝ) / (m : ℝ)) / largestRoot (scaledLaguerre d m) - 1| < δ

end Audit.A2678s36
