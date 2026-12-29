import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10780s1

-- arXiv:1106.3625v1, p. 2, Section 1.1, after (2).
-- For fixed parameters, the strong statement is the universal conclusion
-- of Theorem 9, with the support pattern of Definition 8.
def claim_1 : Prop :=
  ∀ k r d : ℕ, 0 < r → r < k → r ∣ k → 2 ≤ d →
    let h := k / r + (d - 2)
    (∀ (F : Type) [Field F] [Finite F] (P : Fin h → Fin k → F),
      let enc (x : Fin k → F) : (Fin k ⊕ Fin h) → F :=
        Sum.elim x (fun j => ∑ i : Fin k, P j i * x i)
      let wt (x : Fin k → F) := {a : Fin k ⊕ Fin h | enc x a ≠ 0}.ncard
      let distance :=
        (∀ x : Fin k → F, (∃ i, x i ≠ 0) → d ≤ wt x) ∧
        (∃ x : Fin k → F, (∃ i, x i ≠ 0) ∧ wt x = d)
      -- [REPAIR] Definition 2 leaves the exclusion implicit. Recovery uses
      -- other coordinates, as specified in the abstract and Section 1.
      let infoLocality :=
        ∀ i : Fin k, ∃ R : Finset (Fin k ⊕ Fin h),
          Sum.inl i ∉ R ∧ R.card ≤ r ∧
          ∃ a : (Fin k ⊕ Fin h) → F, ∀ x : Fin k → F,
            x i = ∑ j ∈ R, a j * enc x j
      let canonical :=
        ∃ L : Finset (Fin h), L.card = k / r ∧
          (∀ j ∈ L, {i : Fin k | P j i ≠ 0}.ncard = r) ∧
          (∀ i : Fin k, ∃! j : Fin h, j ∈ L ∧ P j i ≠ 0) ∧
          (∀ j : Fin h, j ∉ L → ∀ i : Fin k, P j i ≠ 0)
      distance → infoLocality → canonical) →
    -- The necessity sentence prints r < d + 3, unlike the preceding sentence.
    r < d + 3

end Audit.A10780s1
