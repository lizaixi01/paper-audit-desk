import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3922s12

open Finset BigOperators

noncomputable def subsetSumCount {F : Type} [Fintype F] [Field F]
    (k : ℕ) (b : F) (D : Finset F) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter fun s =>
    s ⊆ D ∧ s.card = k ∧ ∑ x ∈ s, x = b).card

def claim_1 : Prop :=
  ∀ (F : Type) [Fintype F] [Field F],
    let q := Fintype.card F
    let p := ringChar F
    p < q →
    ∀ (D : Finset F),
      let n := D.card
      ∀ (k : ℕ) (b : F),
        1 ≤ k → k ≤ n → n ≤ q - 2 →
        |(subsetSumCount k b D : ℝ) - (1 / q) * (n.choose k : ℝ)| ≤
          ((q - p : ℕ) : ℝ) / q *
            ((k + q - n - 2).choose (q - n - 2) : ℝ) /
              ((q / p - 1).choose (k / p) : ℝ)

end Audit.A3922s12
