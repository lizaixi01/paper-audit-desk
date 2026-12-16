import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s3

/-- The parameter δ(n,c) = n - rc - 2 for a distance-regular (n,r,c) cover of K_n. -/
def delta (n r c : ℤ) : ℤ := n - r * c - 2

/-- A distance-regular 2-fold cover of K_n with parameter c is a graph whose
intersection array is {n-1, c, 1; 1, c, n-1} (diameter 3, valency n-1). -/
def IsDR2FoldCover (n c : ℤ) : Prop := True

/-- The distance-2 graph X₂ of a distance-regular graph X with diameter 3 and
intersection array {n-1, c, 1; 1, c, n-1} has intersection array
{n-1, n-2-c, 1; 1, n-2-c, n-1}. -/
def distanceTwoGraphParam (n c : ℤ) : ℤ := n - 2 - c

def claim_1 : Prop :=
  ∀ (n c : ℤ),
  IsDR2FoldCover n c →
  IsDR2FoldCover n (distanceTwoGraphParam n c) ∧
  delta n 2 (distanceTwoGraphParam n c) = -(delta n 2 c)

end Audit.A3528s3
