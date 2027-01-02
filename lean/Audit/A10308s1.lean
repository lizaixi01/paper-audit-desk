import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10308s1

def isFinMatroid {n : ℕ} (bases : Finset (Finset (Fin n))) : Prop :=
  bases.Nonempty ∧
  ∀ B1 ∈ bases, ∀ B2 ∈ bases, ∀ e ∈ B1 \ B2, ∃ f ∈ B2 \ B1, insert f (B1.erase e) ∈ bases

noncomputable def matRank {n : ℕ} (bases : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) : ℕ :=
  bases.sup (fun B => (B ∩ S).card)

def isFlat {n : ℕ} (bases : Finset (Finset (Fin n))) (K : Finset (Fin n)) : Prop :=
  ∀ e : Fin n, e ∉ K → matRank bases (insert e K) > matRank bases K

def isStrictFlag {n k : ℕ} (F : Fin (k + 2) → Finset (Fin n)) : Prop :=
  F 0 = ∅ ∧ F ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = Finset.univ ∧ StrictMono F

noncomputable def minWeightBases {n k : ℕ} (bases : Finset (Finset (Fin n)))
    (F : Fin (k + 2) → Finset (Fin n)) : Finset (Finset (Fin n)) :=
  open Classical in
  bases.filter (fun B =>
    ∀ i : Fin (k + 1),
      (B ∩ (F i.succ \ F i.castSucc)).card =
        matRank bases (F i.succ) - matRank bases (F i.castSucc))

def isMinorBasis {n : ℕ} (bases : Finset (Finset (Fin n)))
    (T S : Finset (Fin n)) (J : Finset (Fin n)) : Prop :=
  J ⊆ S \ T ∧
  ∃ I : Finset (Fin n),
    I ⊆ T ∧ (∃ B ∈ bases, I ⊆ B) ∧ I.card = matRank bases T ∧
    (∃ B' ∈ bases, J ∪ I ⊆ B') ∧ (J ∪ I).card = matRank bases S

noncomputable def directSumMinorsBases {n k : ℕ} (bases : Finset (Finset (Fin n)))
    (F : Fin (k + 2) → Finset (Fin n)) : Finset (Finset (Fin n)) :=
  open Classical in
  (Finset.univ : Finset (Finset (Fin n))).filter (fun B =>
    ∀ i : Fin (k + 1),
      isMinorBasis bases (F i.castSucc) (F i.succ) (B ∩ (F i.succ \ F i.castSucc)))

def claim_1 : Prop :=
  ∀ (n k : ℕ) (bases : Finset (Finset (Fin n))) (F : Fin (k + 2) → Finset (Fin n)),
    isFinMatroid bases → isStrictFlag F →
    minWeightBases bases F = directSumMinorsBases bases F ∧
    Nonempty
      ({K : Finset (Fin n) // isFlat (minWeightBases bases F) K} ≃o
        (∀ i : Fin (k + 1),
          {K : Finset (Fin n) // isFlat bases K ∧ F i.castSucc ⊆ K ∧ K ⊆ F i.succ}))

end Audit.A10308s1
