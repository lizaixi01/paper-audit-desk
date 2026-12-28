import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10339s3

open scoped Classical

-- Green and Tao, math/0703668v1, Proposition 4.1 (lines 477–480).
-- [REPAIR] Line 478 reuses m. Write n for the ambient dimension, as in
-- line 482, and reserve m for the dimension in lines 507–509 and 512–513.
-- The constant implicit in ≫ is positive and independent of n, A and K.
def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (A : Finset (Fin n → ZMod 2)) (K : ℝ),
      -- Line 118 defines the doubling constant only for nonempty sets.
      A.Nonempty →
      let e : Fin n → Fin n → ZMod 2 := fun i j => if j = i then 1 else 0
      -- Lines 158–161. Index i in Fin n denotes coordinate i + 1.
      let downset : Prop :=
        ∀ (i : Fin n) (x : Fin n → ZMod 2), x i = 0 → x + e i ∈ A → x ∈ A
      let shiftMinimal : Prop :=
        ∀ (i j : Fin n) (x : Fin n → ZMod 2),
          i < j → x i = 0 → x j = 0 → x + e j ∈ A → x + e i ∈ A
      let sumset := (A.product A).image (fun p => p.1 + p.2)
      let sigma := (sumset.card : ℝ) / (A.card : ℝ)
      (downset ∧ shiftMinimal) → sigma ≤ K →
      -- For nonempty A, m = floor(log₂ |A|). Zero extension (line 122)
      -- includes the cases m = 0 (only the zero vector) and m = n (all).
      let m := Nat.log 2 A.card
      let base := A.filter (fun x => ∀ i : Fin n, m ≤ i.val → x i = 0)
      (base.card : ℝ) ≥ c * K ^ (-29 : ℤ) * (A.card : ℝ)

end Audit.A10339s3
