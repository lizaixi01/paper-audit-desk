import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030s12

private noncomputable def subsetSumCount {F : Type} [AddCommMonoid F] [DecidableEq F]
    (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  ((D.powersetCard k).filter (fun S => S.sum id = b)).card

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (D : Finset F) (k : ℕ) (b : F),
    let p : ℕ := ringChar F
    let q : ℕ := Fintype.card F
    let n : ℕ := D.card
    p < q →
    1 ≤ k →
    k ≤ n →
    n ≤ q - 2 →
    |(subsetSumCount D k b : ℝ) - (n.choose k : ℝ) / (q : ℝ)| ≤
      ((q : ℝ) - (p : ℝ)) / (q : ℝ) *
        (((k + (q - n - 2)).choose (q - n - 2) : ℕ) : ℝ) *
        (((q / p - 1).choose (k / p) : ℕ) : ℝ)

end Audit.A4030s12
