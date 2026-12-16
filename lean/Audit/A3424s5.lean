import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s5

def delta2 (q m : Nat) : Nat :=
  (q - 1) * q ^ (m - 1) - 1 - q ^ ((m - 1) / 2)

def weightDistribution2Odd (m : Nat) : Nat → Nat :=
  fun w =>
    if w = 0 then 1
    else if w = 2 ^ (m - 1) - 2 ^ ((m - 1) / 2) then
      (2 ^ m - 1) * (2 ^ ((m - 1) / 2) + 1) * 2 ^ ((m - 3) / 2)
    else if w = 2 ^ (m - 1) then
      (2 ^ m - 1) * (2 ^ (m - 1) + 1)
    else if w = 2 ^ (m - 1) + 2 ^ ((m - 1) / 2) then
      (2 ^ m - 1) * (2 ^ ((m - 1) / 2) - 1) * 2 ^ ((m - 3) / 2)
    else 0

def weightDistribution2Even (m : Nat) : Nat → Nat :=
  fun w =>
    if w = 0 then 1
    else if w = 2 ^ (m - 1) - 2 ^ ((m - 2) / 2) then
      (2 ^ (m / 2) - 1) * (2 ^ (m - 1) + 2 ^ ((m - 2) / 2))
    else if w = 2 ^ (m - 1) then
      2 ^ m - 1
    else if w = 2 ^ (m - 1) + 2 ^ ((m - 2) / 2) then
      (2 ^ (m / 2) - 1) * (2 ^ (m - 1) - 2 ^ ((m - 2) / 2))
    else 0

def weightDistributionOddPrimeOdd (q m : Nat) : Nat → Nat :=
  fun w =>
    if w = 0 then 1
    else if w = (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2) then
      (q - 1) * (q ^ m - 1) * (q ^ (m - 1) + q ^ ((m - 1) / 2)) / 2
    else if w = (q - 1) * q ^ (m - 1) then
      (q ^ m - 1) * (q ^ (m - 1) + 1)
    else if w = (q - 1) * q ^ (m - 1) + q ^ ((m - 1) / 2) then
      (q - 1) * (q ^ m - 1) * (q ^ (m - 1) - q ^ ((m - 1) / 2)) / 2
    else 0

def weightDistributionOddPrimeEven (q m : Nat) : Nat → Nat :=
  fun w =>
    if w = 0 then 1
    else if w = (q - 1) * q ^ (m - 1) - q ^ ((m - 2) / 2) then
      (q - 1) * (q ^ ((3 * m - 2) / 2) - q ^ ((m - 2) / 2))
    else if w = (q - 1) * q ^ (m - 1) then
      q ^ m - 1
    else if w = (q - 1) * (q ^ (m - 1) + q ^ ((m - 2) / 2)) then
      q ^ ((m - 2) / 2) * (q ^ m - q ^ ((m + 2) / 2) + q - 1)
    else 0

structure BCHCode (q n delta : Nat) where
  dimension : Nat
  minimumDistance : Nat
  weightDistribution : Nat → Nat

def threeWeight (d : Nat → Nat) : Prop :=
  ∃ a b c : Nat, a < b ∧ b < c ∧
    ∀ w : Nat, 0 < d w ↔ (w = a ∨ w = b ∨ w = c)

def claim_1 : Prop :=
  ∀ q m : Nat,
    q ≥ 2 →
    (∃ p e : Nat, Prime p ∧ q = p ^ e) →
    m > 1 →
    ∃ C : BCHCode q (q ^ m - 1) (delta2 q m),
      C.dimension =
          (if Odd m then 2 * m else (3 * m) / 2) ∧
      C.minimumDistance ≥ delta2 q m + 1 ∧
      ((q = 2 ∧ Odd m) →
        C.minimumDistance = delta2 q m + 1 ∧
        C.weightDistribution = weightDistribution2Odd m) ∧
      ((q = 2 ∧ Even m) →
        C.minimumDistance = delta2 q m + 1 ∧
        C.weightDistribution = weightDistribution2Even m) ∧
      ((Prime q ∧ 2 < q ∧ Odd m) →
        C.minimumDistance = delta2 q m + 1 ∧
        threeWeight C.weightDistribution ∧
        C.weightDistribution = weightDistributionOddPrimeOdd q m) ∧
      ((Prime q ∧ 2 < q ∧ Even m) →
        C.minimumDistance = delta2 q m + 1 ∧
        C.weightDistribution = weightDistributionOddPrimeEven q m)

end Audit.A3424s5
