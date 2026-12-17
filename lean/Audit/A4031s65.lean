import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4031s65

private noncomputable def independentWeight {n : ℕ} (G : SimpleGraph (Fin n))
    (activity : ℝ) : ℝ := by
  classical
  exact ∑ S : Finset (Fin n), if G.IsIndepSet (S : Set (Fin n)) then activity ^ S.card else 0

private def matchesDegrees {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ρ : ℕ →₀ ℚ) : Prop :=
  ∀ d : ℕ, ρ d * (n : ℚ) = ((Finset.univ.filter fun v => G.degree v = d).card : ℚ)

private noncomputable def optimalNormalized (ρ : ℕ →₀ ℚ) (activity : ℝ) : ℝ :=
  sSup {p : ℝ | ∃ (n : ℕ), 0 < n ∧ ∃ (G : SimpleGraph (Fin n)) (dec : DecidableRel G.Adj),
    @matchesDegrees n G dec ρ ∧ p = independentWeight G activity ^ (1 / (n : ℝ))}

private def completeBipartiteWeight (activity : ℝ) (d D : ℕ) : ℝ :=
  (1 + activity) ^ d + (1 + activity) ^ D - 1

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ activity : ℝ, 0 < activity →
    ∃ F : (ℕ →₀ ℚ) → ℝ,
      (∀ ρ, (∀ i, 0 ≤ ρ i) → (∑ i ∈ ρ.support, ρ i) = 1 → F ρ = optimalNormalized ρ activity) ∧
      ∀ ρ, (∀ i, 0 ≤ ρ i) →
        (ρ.support = ∅ → F ρ = (2 : ℝ) ^ (ρ 0 : ℝ)) ∧
        ∀ d D : ℕ, d ∈ ρ.support → D ∈ ρ.support →
          (∀ j ∈ ρ.support, d ≤ j ∧ j ≤ D) →
          (((d : ℚ) * ρ d ≤ (D : ℚ) * ρ D ∧ D ≠ 0) →
            F ρ = completeBipartiteWeight activity d D ^ ((ρ d : ℝ) / D) *
              F (ρ - Finsupp.single d (ρ d) - Finsupp.single D ((d : ℚ) / D * ρ d))) ∧
          ((((D : ℚ) * ρ D ≤ (d : ℚ) * ρ d) ∧ d ≠ 0) →
            F ρ = completeBipartiteWeight activity d D ^ ((ρ D : ℝ) / d) *
              F (ρ - Finsupp.single d ((D : ℚ) / d * ρ D) - Finsupp.single D (ρ D)))

end Audit.A4031s65
