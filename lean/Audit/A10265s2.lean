import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s2

noncomputable def trainingError
    (n1 n2 n3 P : ℕ)
    (x : Fin P → (Fin n1 → ℝ))
    (y : Fin P → (Fin n3 → ℝ))
    (W21 : Matrix (Fin n2) (Fin n1) ℝ)
    (W32 : Matrix (Fin n3) (Fin n2) ℝ) : ℝ :=
  (Finset.univ : Finset (Fin P)).sum fun μ : Fin P =>
    (Finset.univ : Finset (Fin n3)).sum fun i : Fin n3 =>
      (y μ i - (W32.mulVec (W21.mulVec (x μ))) i) ^ 2

def claim_1 : Prop :=
  ∀ (n1 n2 n3 P : ℕ),
    0 < n1 → 0 < n2 → 0 < n3 → 0 < P →
    ∀ (x : Fin P → (Fin n1 → ℝ))
      (y : Fin P → (Fin n3 → ℝ)),
      (∃ μ : Fin P, x μ ≠ 0) →
      ¬ ConvexOn ℝ
        (Set.univ : Set (Matrix (Fin n2) (Fin n1) ℝ × Matrix (Fin n3) (Fin n2) ℝ))
        (fun W => trainingError n1 n2 n3 P x y W.1 W.2)

end Audit.A10265s2
