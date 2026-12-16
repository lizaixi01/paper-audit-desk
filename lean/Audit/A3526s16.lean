import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s16

def CrossDependentFam (s N : Nat) (families : Fin (s + 1) → Finset (Finset (Fin N))) : Prop :=
  ¬ ∃ choice : Fin (s + 1) → Finset (Fin N),
    (∀ i, choice i ∈ families i) ∧ ∀ i j, i ≠ j → Disjoint (choice i) (choice j)

def NestedFam (s N : Nat) (families : Fin (s + 1) → Finset (Finset (Fin N))) : Prop :=
  ∀ i : Fin s, families i.succ ⊆ families i.castSucc

def IsTMatchingFam (l t N : Nat) (matching : Finset (Finset (Fin N))) : Prop :=
  matching.card = t ∧ (∀ A ∈ matching, A.card = l) ∧
    ∀ A ∈ matching, ∀ B ∈ matching, B ≠ A → Disjoint A B

def claim_1 : Prop :=
  ∀ s x q t l N : Nat,
    1 ≤ x → x ≤ s + 1 → 1 ≤ q → q ≤ s + 1 → s + x + 1 ≤ t → t * l ≤ N →
    ∀ (families : Fin (s + 1) → Finset (Finset (Fin N)))
      (matching : Finset (Finset (Fin N))),
      (∀ i, ∀ A ∈ families i, A.card = l) →
      CrossDependentFam s N families →
      NestedFam s N families →
      IsTMatchingFam l t N matching →
      (((matching ∩ families (Fin.last s)).card ≥ x →
        (∑ i : Fin s, ((matching ∩ families i.castSucc).card : ℚ)) +
            (q : ℚ) * ((matching ∩ families (Fin.last s)).card : ℚ) ≤
          (s : ℚ) * (t : ℚ) +
            (q : ℚ) * ((matching ∩ families (Fin.last s)).card : ℚ) -
            (s : ℚ) * (x : ℚ)) ∧
      ((matching ∩ families (Fin.last s)).card ≤ x →
        (∑ i : Fin s, ((matching ∩ families i.castSucc).card : ℚ)) +
            (q : ℚ) * ((matching ∩ families (Fin.last s)).card : ℚ) ≤
          (s : ℚ) * (t : ℚ) -
            ((matching ∩ families (Fin.last s)).card : ℚ) *
              ((x : ℚ) -
                (q : ℚ) * ((matching ∩ families (Fin.last s)).card : ℚ) /
                  ((s : ℚ) + 1))))

end Audit.A3526s16
