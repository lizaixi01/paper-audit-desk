import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3713s43

def sizeGrowthSum (s : Nat → Nat) (ell : Nat) : Nat :=
  Finset.sum (Finset.Icc 1 ell) (fun i => s i)

def rankGrowthSum (t : Nat → Nat) (ell : Nat) : Nat :=
  Finset.sum (Finset.Icc 1 ell) (fun i => t i)

def adjustedEarlierRankSum (t : Nat → Nat) (ell : Nat) : Nat :=
  Finset.sum (Finset.Icc 1 (ell - 1)) (fun i => t i + 1)

def claim_1 : Prop :=
  ∀ (k r ell : Nat) (s t : Nat → Nat) (rankUnionLast : Nat),
    0 < r →
    0 < ell →
    rankUnionLast = k →
    ell ≥ Nat.ceil (k / r) →
    rankGrowthSum t ell = k - 1 →
    (∀ i ∈ Finset.Icc 1 ell, s i ≤ r + 1) →
    (∀ i ∈ Finset.Icc 1 ell, t i ≤ r) →
    (∀ i ∈ Finset.Icc 1 (ell - 1), t i + 1 ≤ s i) →
    1 ≤ t ell →
    t ell ≤ s ell →
    sizeGrowthSum s ell = adjustedEarlierRankSum t ell + t ell ∧
      adjustedEarlierRankSum t ell + t ell = k + Nat.ceil (k / r) - 2

end Audit.A3713s43
