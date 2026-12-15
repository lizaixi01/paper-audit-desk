import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s2

open Set Filter Topology

noncomputable def supportFn {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun w : EuclideanSpace ℝ (Fin d) => inner ℝ v w) '' S)

noncomputable def minValue {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  z c

noncomputable def optimalSet {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {w | w ∈ S ∧ inner ℝ c w = z c}

noncomputable def spoLoss {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (prediction realized : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun w : EuclideanSpace ℝ (Fin d) => inner ℝ realized w) ''
    optimalSet S z prediction) - z realized

def claim_1 : Prop :=
  ∀ (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → ℝ),
    S.Nonempty →
    IsCompact S →
    Convex ℝ S →
    (∀ c : EuclideanSpace ℝ (Fin d),
      IsLeast ((fun w : EuclideanSpace ℝ (Fin d) => inner ℝ c w) '' S) (z c)) →
    ∀ prediction realized : EuclideanSpace ℝ (Fin d),
      Antitone (fun α : ℝ =>
        supportFn S (realized - α • prediction) + α * z prediction) ∧
      Tendsto
        (fun α : ℝ =>
          supportFn S (realized - α • prediction) + α * z prediction - z realized)
        atTop (𝓝 (spoLoss S z prediction realized))

end Audit.A3540s2
