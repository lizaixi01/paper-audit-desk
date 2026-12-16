import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s9

noncomputable def inradius (D : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin D))) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ x : EuclideanSpace ℝ (Fin D), Metric.ball x r ⊆ Ω}

def latticePoints (D : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin D))) : Set (Fin D → ℤ) :=
  {x : Fin D → ℤ | (EuclideanSpace.equiv (Fin D) ℝ).symm (fun i => (x i : ℝ)) ∈ Ω}

noncomputable def avgOnLattice (D : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (f : (Fin D → ℤ) → ℝ) : ℝ :=
  (∑ᶠ x ∈ latticePoints D Ω, f x) / ((latticePoints D Ω).ncard : ℝ)

noncomputable def avgMod (D : ℕ) (m : ℕ) (f : (Fin D → ℤ) → ℝ) : ℝ :=
  (∑ y : Fin D → Fin m, f (fun i => ((y i).val : ℤ))) / ((m : ℝ) ^ D)

/-- Corollary C.3 (Averaging lemma) of math/0610050v2. -/
def claim_1 : Prop :=
  ∀ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (f : (Fin D → ℤ) → ℝ),
        (∀ x : Fin D → ℤ, 0 ≤ f x) →
        (∀ x k : Fin D → ℤ, f (fun i => x i + (m : ℤ) * k i) = f x) →
        ∀ Ω : Set (EuclideanSpace ℝ (Fin D)),
          IsOpen Ω →
          Bornology.IsBounded Ω →
          Convex ℝ Ω →
          C * (m : ℝ) ≤ inradius D Ω →
          |avgOnLattice D Ω f - avgMod D m f| ≤
            K * ((m : ℝ) / inradius D Ω) * avgMod D m f

end Audit.A3138s9
