import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8889s1

open Classical

noncomputable def AalphaMat {n : ℕ} (G : SimpleGraph (Fin n)) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then α * (G.degree i : ℝ) else if G.Adj i j then 1 - α else 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (k : Fin n) (G : SimpleGraph (Fin n)) (α : ℝ),
    2 ≤ k.val + 1 →
    α > (1 / 2 : ℝ) →
    ∀ (hA : (AalphaMat G α).IsHermitian),
      (((Finset.univ.filter fun i =>
          α * n - 1 < hA.eigenvalues i).card < k.val + 1 ∧
        k.val + 1 ≤ (Finset.univ.filter fun i =>
          α * n - 1 ≤ hA.eigenvalues i).card) ↔
        k.val + 1 ≤ (Finset.univ.filter fun v =>
          G.degree v = n - 1).card)

end Audit.A8889s1
