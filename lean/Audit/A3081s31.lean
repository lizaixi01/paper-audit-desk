import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s31

def groundSet (n : ℕ) : Finset ℕ := Finset.Icc 1 n

def rSubsets (n r : ℕ) : Finset (Finset ℕ) := (groundSet n).powersetCard r

def IsIntersecting (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∩ B ≠ ∅

def setShift (i j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if i ∈ A ∧ j ∉ A then (A \ {i}) ∪ {j} else A

def setShiftPrime (i j : ℕ) (F : Finset (Finset ℕ)) (A : Finset ℕ) : Finset ℕ :=
  if setShift i j A ∉ F then setShift i j A else A

def familyShift (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image (fun A => setShiftPrime i j F A)

def IsShifted (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ i j : ℕ, 1 ≤ j → j < i → i ≤ n → familyShift i j F = F

def kappa (F : Finset ℕ) : ℕ :=
  ((Finset.range (F.card + 1)).filter
    (fun k => (F ∩ Finset.Icc 1 (2 * k)).card = k)).sup id

def phi (F : Finset ℕ) : Finset ℕ :=
  if 1 ∈ F then F else symmDiff F (Finset.Icc 1 (2 * kappa F))

def Xj (F : Finset ℕ) (j : ℕ) : ℤ :=
  ((F \ Finset.Icc 1 j).card : ℤ) - ((F ∩ Finset.Icc 1 j).card : ℤ)

def claim_1 : Prop :=
  ∀ (n r : ℕ) (F : Finset (Finset ℕ)) (F₁ F₂ : Finset ℕ),
    1 ≤ r → r ≤ n / 2 → F ⊆ rSubsets n r → IsShifted n F → IsIntersecting F →
    F₁ ∈ F → F₂ ∈ F → 1 ∈ F₁ → 1 ∉ F₂ → phi F₂ = F₁ →
    Xj F₂ (2 * kappa F₂) = 0 ∧ 0 < Xj F₂ n ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ n → |Xj F₂ j - Xj F₂ (j + 1)| = 1

end Audit.A3081s31
