import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10784s1

-- arXiv:1106.3625v1, Appendix A, Theorem 28, the argument preceding (21).
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k h : ℕ),
    k + h ≤ Fintype.card F →
    ∀ (c : Fin h → Fin k → F),
    let supp (x : Fin k → F) := Finset.univ.filter (fun i => x i ≠ 0)
    let neighbors (A : Finset (Fin k)) (B : Finset (Fin h)) :=
      B.filter (fun j => ∃ i ∈ A, c j i ≠ 0)
    -- [REPAIR] Definition 19 swaps the index ranges. Use k rows and h columns as in Definition 18 and the matrix convention immediately below it.
    let matched (A : Finset (Fin k)) (B : Finset (Fin h)) :=
      ∃ e : ↥A ≃ ↥B, ∀ i : ↥A, c (e i).val i.val ≠ 0
    let submatrix (A : Finset (Fin k)) (B : Finset (Fin h))
        (x : ↥B → F) (i : ↥A) := ∑ j : ↥B, x j * c j.val i.val
    (∀ (A : Finset (Fin k)) (B : Finset (Fin h)),
      matched A B → Function.Bijective (submatrix A B)) →
    ∀ (I : Finset (Fin k)) (J : Finset (Fin h)),
    -- [REPAIR] The strict Hall condition in Theorem 28 is for nonempty subsets. The empty subset would require 0 < 0.
    (∀ A ⊆ I, A.Nonempty → A.card < (neighbors A J).card) →
    (∀ j ∈ J, ∃ i ∈ I, c j i ≠ 0) →
    ∀ j₀ ∈ J,
    let J' := J.erase j₀
    (∀ A ⊆ I, A.card ≤ (neighbors A J').card) ∧
    ∃ B ⊆ J', B.card = I.card ∧ matched I B ∧
      Function.Bijective (submatrix I B) ∧
      (∃ i ∈ I, c j₀ i ≠ 0) ∧
      ∃ μ : Fin h → F,
        (∃ j ∈ B, μ j ≠ 0) ∧
        (∀ i ∈ I, c j₀ i = ∑ j ∈ B, μ j * c j i) ∧
        let residual (i : Fin k) := c j₀ i - ∑ j ∈ B, μ j * c j i
        let covered (S : Finset (Fin h)) := S.biUnion (fun j => supp (c j))
        let active := insert j₀ (B.filter (fun j => μ j ≠ 0))
        let eliminated := covered active \ supp residual
        (∀ i ∈ I, residual i = 0) ∧
        supp residual ⊆ covered (insert j₀ B) \ I ∧
        -- [REPAIR] Definition 23 counts only columns with nonzero coefficients. The counting inference assumes actual elimination of I from their union.
        (I ⊆ eliminated →
          I.card + 1 ≤ active.card ∧ (∀ j ∈ B, μ j ≠ 0) ∧
          eliminated = I ∧ supp residual = covered (insert j₀ B) \ I)

end Audit.A10784s1
