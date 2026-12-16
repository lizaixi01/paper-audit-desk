import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s12

def seg (j n : ℕ) : Finset ℕ := Finset.Icc j n

def rsubsets (n r : ℕ) : Finset (Finset ℕ) := (seg 1 n).powersetCard r

def starAt (n r x : ℕ) : Finset (Finset ℕ) :=
  (rsubsets n r).filter (fun A => x ∈ A)

def shiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if i ∈ A ∧ j ∉ A then (A \ {i}) ∪ {j} else A

def shiftFamily (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image (fun A => if shiftSet i j A ∈ F then A else shiftSet i j A)

def IsShifted (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ i j : ℕ, 1 ≤ j → j < i → i ≤ n → shiftFamily i j F = F

def IsIntersecting (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

noncomputable def kappaAt (F : Finset ℕ) : ℕ :=
  sSup {k : ℕ | (F ∩ seg 1 (2 * k)).card = k}

noncomputable def phiMap (F : Finset ℕ) : Finset ℕ :=
  if 1 ∈ F then F
  else (F \ seg 1 (2 * kappaAt F)) ∪ (seg 1 (2 * kappaAt F) \ F)

def setC (r : ℕ) : Finset ℕ := seg 2 (r + 1)

noncomputable def phiPrimeMap (r : ℕ) (F : Finset ℕ) : Finset ℕ :=
  if F = setC r then setC r else phiMap F

def claim_1 : Prop :=
  ∀ (n r : ℕ) (F' : Finset (Finset ℕ)),
    2 ≤ r → (r : ℚ) < (n : ℚ) / 2 →
    F' ⊆ rsubsets n r →
    IsShifted n F' →
    IsIntersecting F' →
    (¬ ∃ x : ℕ, ∀ F ∈ F', x ∈ F) →
    (∀ F ∈ F', phiPrimeMap r F ∈ starAt n r 1) ∧
    Set.InjOn (phiPrimeMap r) (F' : Set (Finset ℕ))

end Audit.A3081s12
