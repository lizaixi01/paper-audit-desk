import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s4

open scoped BigOperators

noncomputable def uotTotalMass (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i

noncomputable def uotB (n : ℕ) (η : ℝ) (C : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => Real.exp (u i / η) * Real.exp (-C i j / η) * Real.exp (v j / η)

noncomputable def uotRowSum (n : ℕ) (η : ℝ) (C : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, uotB n η C u v i j

noncomputable def uotColSum (n : ℕ) (η : ℝ) (C : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, uotB n η C u v i j

noncomputable def uotDualObjective (n : ℕ) (η τ : ℝ)
    (C : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) (u v : Fin n → ℝ) : ℝ :=
  η * (∑ i : Fin n, ∑ j : Fin n, Real.exp ((u i + v j - C i j) / η)) +
    τ * (∑ i : Fin n, Real.exp (-u i / τ) * a i) +
    τ * (∑ j : Fin n, Real.exp (-v j / τ) * b j)

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (a b : Fin n → ℝ),
      (∀ i : Fin n, 0 ≤ a i) →
      (∀ j : Fin n, 0 ≤ b j) →
      (0 < uotTotalMass n a) →
      (0 < uotTotalMass n b) →
      ∀ (C : Fin n → Fin n → ℝ),
        (∀ i j : Fin n, 0 ≤ C i j) →
        ∀ (η τ : ℝ), 0 < η → 0 < τ →
          ∀ (uStar vStar : Fin n → ℝ),
            (∀ u v : Fin n → ℝ,
              uotDualObjective n η τ C a b uStar vStar ≤
                uotDualObjective n η τ C a b u v) →
            (∀ i : Fin n,
              uStar i / τ =
                Real.log (a i) - Real.log (uotRowSum n η C uStar vStar i)) ∧
            (∀ j : Fin n,
              vStar j / τ =
                Real.log (b j) - Real.log (uotColSum n η C uStar vStar j))

end Audit.A2710s4
