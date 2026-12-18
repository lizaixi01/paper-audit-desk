import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4259s34

private noncomputable def isPartition {U : Type} [Fintype U] [DecidableEq U]
    {r : ℕ} (X : Fin r → Finset U) : Prop :=
  (∀ i j : Fin r, i ≠ j → Disjoint (X i) (X j)) ∧
  (Finset.univ.biUnion X = Finset.univ)

private noncomputable def partitionEnergy {U : Type} [Fintype U] [DecidableEq U]
    {r s : ℕ} (X : Fin r → Finset U) (Y : Fin s → Finset U) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin s,
    ((Y j).card : ℝ) / (Fintype.card U : ℝ) *
      ((((X i ∩ Y j).card : ℝ) / ((Y j).card : ℝ)) ^ 2)

def claim_1 : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (_hU : Nonempty U)
    (r s : ℕ) (X : Fin r → Finset U) (Y : Fin s → Finset U),
    isPartition X →
    isPartition Y →
    (∀ j : Fin s, (Y j).Nonempty) →
    partitionEnergy X Y ≤ 1 ∧
    (∑ j : Fin s, ((Y j).card : ℝ) / (Fintype.card U : ℝ) = 1) ∧
    (∀ (idxX : U → Fin r) (idxY : U → Fin s),
      (∀ u : U, u ∈ X (idxX u)) →
      (∀ u : U, u ∈ Y (idxY u)) →
      partitionEnergy X Y =
        (1 / (Fintype.card U : ℝ)) *
          ∑ u : U, ((X (idxX u) ∩ Y (idxY u)).card : ℝ) / ((Y (idxY u)).card : ℝ))

end Audit.A4259s34
