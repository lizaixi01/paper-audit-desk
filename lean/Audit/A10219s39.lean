import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s39

noncomputable def stdBasis (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i (1 : ℝ)

noncomputable def projNormSq (n : ℕ)
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (i : Fin n) : ℝ :=
  1 - (⨅ v : U, ‖stdBasis n i - (v : EuclideanSpace ℝ (Fin n))‖ ^ 2)

noncomputable def coherence (n : ℕ)
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ((n : ℝ) / (Module.finrank ℝ U : ℝ)) *
    (⨆ i : Fin n, projNormSq n U i)

def flatVector (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, |v i| = 1 / Real.sqrt (n : ℝ)

def spannedByFlatVectors (n : ℕ)
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ S : Set (EuclideanSpace ℝ (Fin n)),
    (∀ v ∈ S, flatVector n v) ∧ U = Submodule.span ℝ S

def containsStdBasis (n : ℕ)
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ i : Fin n, stdBasis n i ∈ U

def claim_1 : Prop :=
  ∀ (n r : ℕ), 0 < n → 0 < r →
    ∀ U : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ U = r →
        (1 ≤ coherence n U ∧
          coherence n U ≤ (n : ℝ) / (r : ℝ) ∧
          (spannedByFlatVectors n U → coherence n U = 1) ∧
          (containsStdBasis n U →
            coherence n U = (n : ℝ) / (r : ℝ)))

end Audit.A10219s39
