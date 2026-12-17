import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030s13

private noncomputable def subsetSumCount {F : Type} [AddCommMonoid F] [DecidableEq F]
    (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  ((D.powersetCard k).filter (fun S => S.sum id = b)).card

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (b : F),
    let q : ℕ := Fintype.card F
    let D : Finset F := Finset.univ.erase 0
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ q - 1 ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ m →
        subsetSumCount D i b ≤ subsetSumCount D j b) ∧
      (∀ i j : ℕ, m ≤ i → i ≤ j → j ≤ q - 1 →
        subsetSumCount D j b ≤ subsetSumCount D i b)

end Audit.A4030s13
