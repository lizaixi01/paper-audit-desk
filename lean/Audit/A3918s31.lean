import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3918s31

def seg (j : ℕ) : Finset ℕ := Finset.Icc 1 j

def kappaOf (n : ℕ) (F : Finset ℕ) : ℕ :=
  Nat.findGreatest (fun k => (F ∩ seg (2 * k)).card = k) n

def xVal (F : Finset ℕ) (j : ℕ) : ℤ :=
  ((F \ seg j).card : ℤ) - ((F ∩ seg j).card : ℤ)

def ijShiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if i ∈ A ∧ j ∉ A then (A \ {i}) ∪ {j} else A

def ijShiftFam (i j : ℕ) (Fam : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  Fam.image (fun A => if ijShiftSet i j A ∈ Fam then A else ijShiftSet i j A)

def phiOf (n : ℕ) (F : Finset ℕ) : Finset ℕ :=
  if 1 ∈ F then F else (F \ seg (2 * kappaOf n F)) ∪ (seg (2 * kappaOf n F) \ F)

def claim_1 : Prop :=
  ∀ (n r : ℕ) (Fam : Finset (Finset ℕ)) (F1 F2 : Finset ℕ),
    1 ≤ r →
    (r : ℚ) ≤ (n : ℚ) / 2 →
    (∀ A ∈ Fam, A ⊆ seg n ∧ A.card = r) →
    (∀ i j : ℕ, 1 ≤ j → j < i → i ≤ n → ijShiftFam i j Fam = Fam) →
    (∀ A ∈ Fam, ∀ B ∈ Fam, (A ∩ B).Nonempty) →
    F1 ∈ Fam →
    F2 ∈ Fam →
    1 ∈ F1 →
    1 ∉ F2 →
    phiOf n F2 = F1 →
    1 ≤ 2 * kappaOf n F2 →
    2 * kappaOf n F2 ≤ n →
    (F2 ∩ seg (2 * kappaOf n F2)).card = kappaOf n F2 →
    xVal F2 (2 * kappaOf n F2) = 0 ∧
    xVal F2 n > 0 ∧
    ∀ j : ℕ, 1 ≤ j → j + 1 ≤ n → |xVal F2 j - xVal F2 (j + 1)| = 1

end Audit.A3918s31
