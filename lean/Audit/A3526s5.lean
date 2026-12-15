import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s5

def shadow {n k : ℕ} (G : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  G.biUnion fun F => F.powersetCard (k - 1)

def shiftPrec {α : Type*} [LinearOrder α] (k : ℕ)
    (A B : Finset α) : Prop :=
  ∃ (hA : A.card = k) (hB : B.card = k), A ≠ B ∧
    ∀ i : Fin k, (Finset.orderEmbOfFin A hA) i ≤ (Finset.orderEmbOfFin B hB) i

def initialFamily {n k : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B : Finset (Fin n), shiftPrec k B A → B ∈ F

def hasMatching {n k r : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∃ M : Finset (Finset (Fin n)), M ⊆ F ∧ M.card = r ∧
    ∀ A ∈ M, A.card = k ∧
    ∀ B ∈ M, ∀ C ∈ M, A ≠ B → Disjoint A B

def emptySection {n k s : ℕ} (F : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  (F.filter fun A => ∀ x ∈ A, s < x.val).image
    (fun A => A.filter fun x => s < x.val)

def claim_1 : Prop :=
  ∀ (n k s : ℕ) (F : Finset (Finset (Fin n))),
    (∀ A ∈ F, A.card = k) →
    initialFamily (k := k) F →
    ¬hasMatching (k := k) (r := s + 1) F →
    s * (shadow (k := k) (emptySection (k := k) (s := s) F)).card ≥
      (emptySection (k := k) (s := s) F).card

end Audit.A3526s5
