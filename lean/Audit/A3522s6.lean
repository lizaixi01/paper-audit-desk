import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s6

noncomputable def graphSpectralRadius (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ :=
  haveI : DecidableRel G.Adj := fun a b => Classical.propDecidable _
  sSup {μ : ℝ | ∃ v : V → ℝ, v ≠ 0 ∧ (G.adjMatrix ℝ).mulVec v = μ • v}

noncomputable def spectralRadiusOrder (μ : ℝ) : ℕ∞ :=
  sInf ((fun k : ℕ => (k : ℕ∞)) ''
    {k : ℕ | ∃ G : SimpleGraph (Fin k),
      graphSpectralRadius (Fin k) G = μ})

def equiangularFamily (α : ℝ) (d N : ℕ) : Prop :=
  ∃ v : Fin N → EuclideanSpace ℝ (Fin d),
    (∀ i, ‖v i‖ = 1) ∧
    (∀ i j, i ≠ j → inner ℝ (v i) (v j) = α ∨ inner ℝ (v i) (v j) = -α)

noncomputable def Nα (α : ℝ) (d : ℕ) : ℕ :=
  sSup {N : ℕ | equiangularFamily α d N}

def claim_1 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    ∀ d : ℕ, 0 < d →
      (d ≤ Nα α d) ∧
      (∀ k : ℕ, spectralRadiusOrder ((1 - α) / (2 * α)) = (k : ℕ∞) →
        ⌊(k : ℝ) * ((d : ℝ) - 1) / ((k : ℝ) - 1)⌋ ≤ (Nα α d : ℤ))

end Audit.A3522s6
