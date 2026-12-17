import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s10

open Set
open scoped ENNReal

abbrev RealCoordinates (d : ℕ) := Fin d → ℝ
abbrev IntegerCoordinates (d : ℕ) := Fin d → ℤ

def intPoint {d : ℕ} (v : IntegerCoordinates d) : RealCoordinates d :=
  fun i => (v i : ℝ)

noncomputable def inradius {d : ℕ} (K : Set (RealCoordinates d)) : ℝ :=
  sSup {r | 0 ≤ r ∧ ∃ c : RealCoordinates d, ∀ x : RealCoordinates d,
    (∑ i, (x i - c i)^2) < r^2 → x ∈ K}

def translatedCube {d : ℕ} (c : RealCoordinates d) (r : ℝ) : Set (RealCoordinates d) :=
  {x | ∀ i, |x i - c i| ≤ r}

noncomputable def meanOnLattice {d : ℕ} (K : Set (RealCoordinates d))
    (f : IntegerCoordinates d → NNReal) : ℝ≥0∞ := by
  classical
  let S := intPoint ⁻¹' K
  exact if h : S.Finite then
    (∑ x ∈ h.toFinset, (f x : ℝ≥0∞)) / (h.toFinset.card : ℝ≥0∞)
    else 0

def claim_1 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 1 < C ∧ ∃ M : NNReal, 0 < M ∧
    ∀ (Ω : Set (RealCoordinates d)) (f : IntegerCoordinates d → NNReal),
      Convex ℝ Ω → IsCompact Ω → C < inradius Ω →
      meanOnLattice Ω f ≤ (M : ℝ≥0∞) *
        ⨆ y : RealCoordinates d, meanOnLattice (translatedCube y (inradius Ω)) f

end Audit.A3138s10
