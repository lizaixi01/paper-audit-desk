import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4033s10

def uniformFam (n r : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powersetCard r

def fullStar (n r x : ℕ) : Finset (Finset ℕ) :=
  (uniformFam n r).filter (fun F => x ∈ F)

def isIntersecting (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

def shiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A

def shiftFam (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image (fun A => if shiftSet i j A ∉ F then shiftSet i j A else A)

def isShifted (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ j i : ℕ, 1 ≤ j → j < i → i ≤ n → shiftFam i j F = F

def kappa (F : Finset ℕ) : ℕ :=
  ((Finset.range (F.card + 1)).filter (fun k => (F ∩ Finset.Icc 1 (2 * k)).card = k)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩⟩

def phi (F : Finset ℕ) : Finset ℕ :=
  if 1 ∈ F then F else symmDiff F (Finset.Icc 1 (2 * kappa F))

def claim_1 : Prop :=
  ∀ (n r : ℕ), 1 ≤ r → 2 * r < n →
    ∀ (F : Finset (Finset ℕ)),
      F ⊆ uniformFam n r →
      isShifted n F →
      isIntersecting F →
      F.image phi = fullStar n r 1 →
      F = fullStar n r 1

end Audit.A4033s10
