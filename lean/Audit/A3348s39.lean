import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s39

def subsetSumCount {F : Type} [AddCommMonoid F] [DecidableEq F]
    (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  ((D.powersetCard k).filter (fun s => (∑ x ∈ s, x) = b)).card

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (a₁ a₂ : F) (b : F) (k : ℕ),
    2 < Fintype.card F → a₁ ≠ a₂ → 1 ≤ k →
    (subsetSumCount k b ((Finset.univ : Finset F) \ {a₁, a₂}) : ℤ) =
      (subsetSumCount k b ((Finset.univ : Finset F) \ {a₁}) : ℤ) -
        (subsetSumCount (k - 1) (b - a₂)
          ((Finset.univ : Finset F) \ {a₁, a₂}) : ℤ)

end Audit.A3348s39
