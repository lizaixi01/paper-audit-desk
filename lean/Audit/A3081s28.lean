import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s28

def interval (a b : ℕ) : Finset ℕ := Finset.Icc a b

def ground (n : ℕ) : Finset ℕ := interval 1 n

def binom (X : Finset ℕ) (r : ℕ) : Finset (Finset ℕ) := X.powersetCard r

def IsIntersecting (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

def nonStar (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ x ∈ ground n, ∃ A ∈ F, x ∉ A

def shiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if i ∈ A ∧ j ∉ A then (A.erase i) ∪ {j} else A

def shiftFamily (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image (fun A => if shiftSet i j A ∈ F then A else shiftSet i j A)

def IsShifted (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ i ∈ ground n, ∀ j ∈ ground n, j < i → shiftFamily i j F = F

def ShiftReachFrom2 (n : ℕ) (F F' : Finset (Finset ℕ)) : Prop :=
  ∃ l : List (Finset (Finset ℕ)), l.head? = some F ∧ l.getLast? = some F' ∧
    ∀ k : ℕ, ∀ h : k + 1 < l.length,
      ∃ i ∈ ground n, ∃ j ∈ interval 2 n, j < i ∧
        shiftFamily i j (l.get ⟨k, by omega⟩) = l.get ⟨k + 1, h⟩

def cSet (r : ℕ) : Finset ℕ := interval 2 (r + 1)

def claim_1 : Prop :=
  ∀ (n r : ℕ), 2 ≤ r → 2 * r < n →
    ∀ F1 : Finset (Finset ℕ), F1 ⊆ binom (ground n) r → IsIntersecting F1 →
      nonStar n F1 →
      (∀ F ∈ shiftFamily 2 1 F1, 1 ∈ F) →
      ∃ Fp1 : Finset (Finset ℕ), ShiftReachFrom2 n F1 Fp1 ∧
        IsShifted n Fp1 ∧
        cSet r ∈ Fp1 ∧
        (∃ G ∈ F1, G ∩ interval 1 2 = {1}) ∧
        ({1} ∪ interval 3 (r + 1)) ∈ Fp1 ∧
        binom (interval 1 (r + 1)) r ⊆
          (Fp1 ∪ (binom (ground n) r).filter (fun G => interval 1 2 ⊆ G))

end Audit.A3081s28
