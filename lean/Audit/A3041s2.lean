import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3041s2

noncomputable def fixedPts {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => σ i = i)

noncomputable def evalWord {n k : ℕ} (σ : Fin k → Equiv.Perm (Fin n)) :
    List (Fin k ⊕ Fin k) → Equiv.Perm (Fin n)
  | [] => 1
  | Sum.inl x :: w => σ x * evalWord σ w
  | Sum.inr x :: w => (σ x)⁻¹ * evalWord σ w

noncomputable def expF {n k : ℕ} (w : List (Fin k ⊕ Fin k)) : ℝ :=
  (∑ σ : Fin k → Equiv.Perm (Fin n),
    (((fixedPts (evalWord σ w)).card : ℝ))) /
    (Fintype.card (Fin k → Equiv.Perm (Fin n)) : ℝ)

def claim_1 : Prop :=
  ∀ (k n t : ℕ) (w : List (Fin k ⊕ Fin k))
    (π : List (Fin k ⊕ Fin k) → ℕ)
    (crit : List (Fin k ⊕ Fin k) → ℕ),
    w.length = t →
    π w = 0 →
    n > t ^ 2 →
    expF (n := n) (k := k) w ≤
      1 + (1 / ((n : ℝ) ^ ((π w : ℤ) - 1))) *
        (crit w +
          ((t : ℝ) ^ (2 + 2 * π w)) / ((n : ℝ) - (t : ℝ) ^ 2))

end Audit.A3041s2
