import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2787s19

def denumerant3 (a b c n : Nat) : Nat :=
  Finset.card
    (Finset.filter
      (fun xyz : (Nat × Nat) × Nat =>
        a * xyz.1.1 + b * xyz.1.2 + c * xyz.2 = n)
      (((Finset.range (n + 1)).product (Finset.range (n + 1))).product
        (Finset.range (n + 1))))

noncomputable def pFrobenius (a b c p : Nat) : Nat :=
  sSup { n : Nat | denumerant3 a b c n ≤ p }

noncomputable def pSylvesterNumber (a b c p : Nat) : Nat :=
  tsum (fun n : Nat => if denumerant3 a b c n ≤ p then 1 else 0)

noncomputable def pSylvesterSum (a b c p : Nat) : Nat :=
  tsum (fun n : Nat => if denumerant3 a b c n ≤ p then n else 0)

noncomputable def pAperyElement (a b c p i : Nat) : Nat :=
  sInf { m : Nat |
    i < a ∧
    m % a = i ∧
    p < denumerant3 a b c m ∧
    (m < a ∨ denumerant3 a b c (m - a) ≤ p) }

def claim_1 : Prop :=
  pAperyElement 5 7 11 4 0 = 50 ∧
  pAperyElement 5 7 11 4 1 = 51 ∧
  pAperyElement 5 7 11 4 2 = 47 ∧
  pAperyElement 5 7 11 4 3 = 53 ∧
  pAperyElement 5 7 11 4 4 = 49 ∧
  pFrobenius 5 7 11 4 = 53 - 5 ∧
  (53 : Nat) - 5 = 48 ∧
  pSylvesterNumber 5 7 11 4 =
    (50 + 51 + 47 + 53 + 49) / 5 - (5 - 1) / 2 ∧
  (50 + 51 + 47 + 53 + 49) / 5 - (5 - 1) / 2 = 48 ∧
  pSylvesterSum 5 7 11 4 =
    (50 ^ 2 + 51 ^ 2 + 47 ^ 2 + 53 ^ 2 + 49 ^ 2) / (2 * 5) -
      (50 + 51 + 47 + 53 + 49) / 2 + (5 ^ 2 - 1) / 12 ∧
  (50 ^ 2 + 51 ^ 2 + 47 ^ 2 + 53 ^ 2 + 49 ^ 2) / (2 * 5) -
      (50 + 51 + 47 + 53 + 49) / 2 + (5 ^ 2 - 1) / 12 = 1129

end Audit.A2787s19
