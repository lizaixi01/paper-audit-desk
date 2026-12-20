import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8666

-- Representation count used in arXiv 1003.3576.
-- repCount A B x counts pairs a in A and b in B with a minus b equal to x.
-- The paper writes this count as r with A minus B as subscript.
-- A Sidon set is a set A with repCount A A x at most 1 for every nonzero x.
-- claim_1 is Theorem 2.1 of the paper, stated for a finite abelian group G.
-- Here B and Bp play the roles of B and B prime in the paper.
-- The number theta is produced by an existential quantifier, with its
-- bound and the counting identity as the two parts of the conclusion.
-- The fourth root of the size of G is written as a square root of a square root.
-- The square root of the product of the sizes of B and Bp is written with Real.sqrt.

def repCount {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (x : G) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ B, if a - b = x then 1 else 0

def claim_1 : Prop :=
  ∀ (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B Bp : Finset G) (δ : ℝ),
    (∀ x : G, x ≠ 0 → repCount A A x ≤ 1) →
    (A.card : ℝ) = Real.sqrt (Fintype.card G : ℝ) - δ →
    ∃ θ : ℝ, |θ| < 1 + (B.card : ℝ) / (Fintype.card G : ℝ) * max 0 δ ∧
      (((B ×ˢ Bp).filter (fun p => p.1 + p.2 ∈ A)).card : ℝ) =
        (A.card : ℝ) / (Fintype.card G : ℝ) * (B.card : ℝ) * (Bp.card : ℝ)
          + θ * Real.sqrt ((B.card : ℝ) * (Bp.card : ℝ))
            * Real.sqrt (Real.sqrt (Fintype.card G : ℝ))

end Audit.A8666
