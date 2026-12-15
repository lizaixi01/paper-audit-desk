import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s12

noncomputable def fallingFactorialReal (x : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (x - (i : ℝ))

noncomputable def realBinomial (x : ℝ) (k : ℕ) : ℝ :=
  fallingFactorialReal x k / ((Nat.factorial k : ℕ) : ℝ)

def subsetSumCount {F : Type*} [Field F] [DecidableEq F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  ((D.powersetCard k).filter (fun s => (∑ x ∈ s, x) = b)).card

def claim_1 : Prop :=
  ∀ (p q n k : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Fact p.Prime],
    CharP F p →
    Fintype.card F = q →
    p < q →
    ∀ (D : Finset F), D.card = n →
      1 ≤ k →
      k ≤ n →
      n ≤ q - 2 →
      ∀ (b : F),
        |(subsetSumCount D k b : ℝ) - (1 / (q : ℝ)) * realBinomial (n : ℝ) k| ≤
          ((q : ℝ) - (p : ℝ)) / (q : ℝ) *
            realBinomial ((k : ℝ) + (q : ℝ) - (n : ℝ) - 2) (q - n - 2) *
            realBinomial ((q : ℝ) / (p : ℝ) - 1) (k / p)

end Audit.A3269s12
