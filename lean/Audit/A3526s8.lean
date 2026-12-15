import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s8

def VSet (m : ℕ) : Finset ℕ := Finset.Icc 1 m

def ksubsets (m k : ℕ) : Finset (Finset ℕ) := (VSet m).powersetCard k

def sortedElt (F : Finset ℕ) (i : ℕ) : ℕ :=
  List.getD (F.sort (fun a b => a ≤ b)) i 0

def isInitial (m k : ℕ) (Gfam : Finset (Finset ℕ)) : Prop :=
  ∀ F ∈ Gfam, ∀ H ∈ ksubsets m k, H ≠ F →
    (∀ i : ℕ, i < k → sortedElt H i ≤ sortedElt F i) → H ∈ Gfam

def shadowOf (k : ℕ) (Gfam : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  Gfam.biUnion (fun F => F.powersetCard (k - 1))

def matchingNumber (Fam : Finset (Finset ℕ)) : ℕ :=
  (Fam.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)).sup Finset.card

def iF (k s : ℕ) (F : Finset ℕ) : ℕ :=
  ((Finset.Icc 1 (k - 1)).filter
    (fun i => i + 1 ≤ (F ∩ Finset.Icc 1 (i * (s + 1) - 1)).card)).sup id

def tailOf (k s : ℕ) (F : Finset ℕ) : Finset ℕ :=
  F \ Finset.Icc 1 (iF k s F * (s + 1) - 1)

def resShadowOf (k s : ℕ) (Gfam : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (shadowOf k Gfam).filter (fun F' => ∃ F ∈ Gfam, tailOf k s F ⊆ F' ∧ F' ⊆ F)

def subfamilyGi (k s : ℕ) (Gfam : Finset (Finset ℕ)) (i : ℕ) : Finset (Finset ℕ) :=
  Gfam.filter (fun F => iF k s F = i)

def claim_1 : Prop :=
  ∀ (m k s : ℕ), 0 < k → 0 < s →
  ∀ Gfam : Finset (Finset ℕ), Gfam ⊆ ksubsets m k →
  isInitial m k Gfam →
  matchingNumber (shadowOf k Gfam) ≤ s →
  (∀ i ∈ Finset.Icc 1 (k - 1),
    ((i : ℚ) + 1) / ((i : ℚ) * (s : ℚ)) * (subfamilyGi k s Gfam i).card ≤
      (resShadowOf k s (subfamilyGi k s Gfam i)).card) ∧
  (∀ i ∈ Finset.Icc 1 (k - 1), ∀ j ∈ Finset.Icc 1 (k - 1), i ≠ j →
    Disjoint (resShadowOf k s (subfamilyGi k s Gfam i))
      (resShadowOf k s (subfamilyGi k s Gfam j)))

end Audit.A3526s8
