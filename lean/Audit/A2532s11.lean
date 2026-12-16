import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2532s11

noncomputable def logLam (lam t : ℝ) : ℝ :=
  if lam = 0 then Real.log (1 + t) else ((1 + t) ^ lam - 1) / lam

def claim_1 : Prop :=
  ∀ (lam : ℝ) (D : ℕ → ℝ) (Dr : ℕ → ℕ → ℝ),
    (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ => D n * t ^ (n + 1) / (Nat.factorial n : ℝ)) (logLam lam t)) →
    (∀ r : ℕ, 0 < r → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ => Dr r n * t ^ (n + r) / (Nat.factorial n : ℝ)) ((logLam lam t) ^ r)) →
    ∀ (r n : ℕ), 0 < r →
      Dr r n =
        ∑ l ∈ (Finset.univ : Finset (Fin r → Fin (n + 1))).filter
          (fun l => (∑ i : Fin r, (l i : ℕ)) = n),
          (Nat.multinomial (Finset.univ : Finset (Fin r)) (fun i => (l i : ℕ)) : ℝ) *
            ∏ i : Fin r, D (l i : ℕ)

end Audit.A2532s11
