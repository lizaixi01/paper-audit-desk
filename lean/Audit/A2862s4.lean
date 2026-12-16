import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2862s4

def eVecZ (n : ℕ) (i : Fin (n + 1)) : Fin n → ℤ :=
  if i.val = 0 then fun _ => -1
  else fun j => if j.val + 1 = i.val then 1 else 0

def eSetZ (n : ℕ) (I : Finset (Fin (n + 1))) : Fin n → ℤ :=
  ∑ i ∈ I, eVecZ n i

def eSetR (n : ℕ) (I : Finset (Fin (n + 1))) : Fin n → ℝ :=
  fun j => (eSetZ n I j : ℝ)

def coneSet (n m : ℕ) (F : Fin m → Finset (Fin (n + 1))) : Set (Fin n → ℝ) :=
  {x | ∃ c : Fin m → ℝ, (∀ j, 0 ≤ c j) ∧ x = ∑ j, c j • eSetR n (F j)}

def negTranslatedCone (n m : ℕ) (F : Fin m → Finset (Fin (n + 1))) (v : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {x | ∃ y ∈ coneSet n m F, x = -y + v}

def isProperFlatFlag (n m : ℕ) (F : Fin m → Finset (Fin (n + 1))) : Prop :=
  (∀ j, (F j).Nonempty ∧ F j ≠ Finset.univ) ∧
  (∀ i j : Fin m, i < j → F i ⊂ F j)

def isTruncProperFlatFlag (n k m : ℕ) (I : Fin m → Finset (Fin (n + 1))) : Prop :=
  isProperFlatFlag n m I ∧ ∀ j, (I j).card ≤ n - k

def truncFanSupport (n k : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ I : Fin (n - k) → Finset (Fin (n + 1)),
    isTruncProperFlatFlag n k (n - k) I ∧ x ∈ coneSet n (n - k) I}

def coneLattice (n : ℕ) (σ : Set (Fin n → ℝ)) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ {x : Fin n → ℤ | (fun j => (x j : ℝ)) ∈ σ}

def isGenericOrderedVec (n k : ℕ) (F : Fin k → Finset (Fin (n + 1))) (v : Fin n → ℝ) : Prop :=
  (∀ j : Fin n, 0 < v j) ∧
  (∀ i j : Fin n, i < j → v i < v j) ∧
  (∀ m : ℕ, m < n - k → ∀ J : Fin m → Finset (Fin (n + 1)),
    isTruncProperFlatFlag n k m J →
    (coneSet n m J ∩ negTranslatedCone n k F v) = ∅)

def claim_1 : Prop :=
  ∀ (n k : ℕ), k ≤ n →
  ∀ (F : Fin k → Finset (Fin (n + 1))) (hF : isProperFlatFlag n k F),
  ∀ (v : Fin n → ℝ), isGenericOrderedVec n k F v →
  let inter := truncFanSupport n k ∩ negTranslatedCone n k F v
  let cond1 := ∃! x, x ∈ inter
  let cond2 := inter.Nonempty
  let cond3 :=
    (∀ i j : Fin k, i < j →
      (F j).min' (hF.1 j).1 < (F i).min' (hF.1 i).1) ∧
    (∀ j : Fin k, 0 < (F j).min' (hF.1 j).1)
  ((cond1 ↔ cond2) ∧ (cond2 ↔ cond3)) ∧
  ((cond1 ∨ cond2 ∨ cond3) →
    ∃! I : Fin (n - k) → Finset (Fin (n + 1)),
      isTruncProperFlatFlag n k (n - k) I ∧
      (coneSet n (n - k) I ∩ negTranslatedCone n k F v).Nonempty ∧
      coneLattice n (coneSet n (n - k) I) +
        coneLattice n (Neg.neg '' coneSet n k F) = ⊤)

end Audit.A2862s4
