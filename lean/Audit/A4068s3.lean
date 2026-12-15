import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4068s3

open scoped BigOperators

def ground (n : ℕ) : Finset ℕ := Finset.Icc 1 n

def ksets (n k : ℕ) : Finset (Finset ℕ) := (ground n).powersetCard k

def isInter (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

def isCross (F G : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty

noncomputable def shiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact if j ∈ A ∧ i ∉ A then insert i (A.erase j) else A

noncomputable def shiftFam (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) := by
  classical
  exact F.image (shiftSet i j) ∪ F.filter (fun A => shiftSet i j A ∈ F)

def isShifted (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n → shiftFam i j F = F

def nonTriv (F : Finset (Finset ℕ)) : Prop :=
  isInter F ∧ ¬ ∃ x : ℕ, ∀ A ∈ F, x ∈ A

def lexLess (A B : Finset ℕ) : Prop :=
  (B \ A).Nonempty ∧
    ∃ a ∈ A \ B, (∀ a' ∈ A \ B, a ≤ a') ∧ (∀ b ∈ B \ A, a < b)

noncomputable def lexSeg (n k m : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (ksets n k).filter (fun A => ((ksets n k).filter (fun B => lexLess B A)).card < m)

noncomputable def deg (F : Finset (Finset ℕ)) (i : ℕ) : ℕ := by
  classical
  exact (F.filter (fun A => i ∈ A)).card

noncomputable def diversity (n : ℕ) (F : Finset (Finset ℕ)) : ℕ := by
  classical
  exact F.card - (ground n).sup (fun i => deg F i)

noncomputable def subAFam (n k : ℕ) (F0 : Finset ℕ) (l : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (ksets n k).filter (fun A => A ∩ ground (2 * l) = F0 ∩ ground (2 * l))

noncomputable def subBFam (n k : ℕ) (F0 : Finset ℕ) (l : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (ksets n k).filter (fun B => B ∩ ground (2 * l) = ground (2 * l) \ F0)

noncomputable def eqFamF (n a j : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (ksets n a).filter (fun A => ground j ⊆ A)

noncomputable def eqFamG (n b j : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (ksets n b).filter (fun G => (G ∩ ground j).Nonempty)

noncomputable def sharpFam (n k u : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (ksets n k).filter (fun A =>
    Finset.Icc 2 u ⊆ A ∨ (1 ∈ A ∧ (A ∩ Finset.Icc 2 u).Nonempty))

def claim_1 : Prop :=
  ∀ (n k : ℕ), 0 < k → 2 * k < n →
    ∀ F : Finset (Finset ℕ), F ⊆ ksets n k → isInter F → isShifted n F →
      (¬ ∃ x : ℕ, ∀ A ∈ F, x ∈ A) →
      ∀ F0 ∈ F, (∀ A ∈ F, ¬ lexLess F0 A) →
      ∀ l : ℕ, 1 ≤ l →
        (F0 ∩ ground (2 * l - 1)).card = l →
        (∀ l' : ℕ, 1 ≤ l' → (F0 ∩ ground (2 * l' - 1)).card = l' → l' ≤ l) →
        let F' := (F \ subAFam n k F0 l) ∪ subBFam n k F0 l
        isInter F' ∧ (∀ B ∈ F', lexLess B F0) ∧ F.card ≤ F'.card

end Audit.A4068s3
