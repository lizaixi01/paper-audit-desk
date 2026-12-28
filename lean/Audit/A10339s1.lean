import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10339s1

-- Green and Tao, math/0703668v1, Lemma 2.6 (i)-(iv).
-- Relabel I increasingly by Fin n. The two bits false and true represent 0 and 1.
def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Set (Fin n → Bool)),
    let lexBefore := fun (x y : Fin n → Bool) =>
      ∃ j : Fin n, x j = false ∧ y j = true ∧ ∀ k : Fin n, j < k → x k = y k
    let sameFibre := fun (J : Finset (Fin n)) (x y : Fin n → Bool) =>
      ∀ i : Fin n, i ∉ J → x i = y i
    -- Within a fibre the largest differing coordinate necessarily belongs to J.
    -- The zero-based rank of x must be smaller than the old fibre size.
    let compress := fun (J : Finset (Fin n)) =>
      {x : Fin n → Bool |
        {y | sameFibre J x y ∧ lexBefore y x}.ncard <
        {y | sameFibre J x y ∧ y ∈ A}.ncard}
    -- [REPAIR] For r > n in (ii) or (iii), use the same |J| ≤ r test as
    -- Definition 2.4, equivalent to using min r n since J lies in Fin n.
    let compressed := fun (r : ℕ) =>
      ∀ J : Finset (Fin n), J.card ≤ r → compress J = A
    let putOne := fun (x : Fin n → Bool) (i k : Fin n) =>
      if k = i then true else x k
    let downset := ∀ (i : Fin n) (x : Fin n → Bool),
      x i = false → putOne x i ∈ A → x ∈ A
    let shiftMinimal := ∀ (i j : Fin n) (x : Fin n → Bool),
      i < j → x i = false → x j = false → putOne x j ∈ A → putOne x i ∈ A
    -- [REPAIR] Include the length-zero segment alongside Definition 2.1's
    -- principal segments. Definition 2.4 requires it for empty fibres, and
    -- Lemma 2.6 allows A itself to be empty.
    let initial := A = ∅ ∨ ∃ y : Fin n → Bool, A = {x | lexBefore x y ∨ x = y}
    compressed 0 ∧
    (compressed 1 ↔ downset) ∧
    (compressed 2 ↔ downset ∧ shiftMinimal) ∧
    (compressed n ↔ initial)

end Audit.A10339s1
