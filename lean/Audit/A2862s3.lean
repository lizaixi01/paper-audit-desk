import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2862s3

structure MatroidData (α : Type*) where
  rank : Finset α → ℕ

def MatroidData.trunc {α : Type*} (M : MatroidData α) (k : ℕ) :
    MatroidData α where
  rank s := min (M.rank s) (k + 1)

def uniformMatroid (α : Type*) : MatroidData α where
  rank s := s.card

structure WeightedFan (α : Type*) where
  cones : Finset (Finset α)
  weight : Finset α → ℤ

structure IntersectionModel (α : Type*) where
  fanOf : MatroidData α → WeightedFan α
  cup : WeightedFan α → WeightedFan α → WeightedFan α
  cremFan : WeightedFan α → WeightedFan α
  deg : WeightedFan α → ℤ
  mu : MatroidData α → ℕ → ℤ

def claim_1 : Prop :=
  ∀ (n r k : ℕ) (M : MatroidData (Fin (n + 1)))
    (I : IntersectionModel (Fin (n + 1))),
    M.rank Finset.univ = r + 1 →
    k ≤ r →
    I.mu M k =
      I.deg
        (I.cup
          (I.fanOf ((uniformMatroid (Fin (n + 1))).trunc (n - k)))
          (I.cremFan (I.fanOf (M.trunc k))))

end Audit.A2862s3
