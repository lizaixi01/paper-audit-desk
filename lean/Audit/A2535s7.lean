import Mathlib

set_option autoImplicit false

namespace Audit.A2535s7

abbrev containsVar (t : Nat × Nat × Nat) (x : Nat) : Prop :=
  x = t.1 ∨ x = t.2.1 ∨ x = t.2.2

def pythConstraints (n : Nat) : Finset (Nat × Nat × Nat) :=
  (Finset.Icc 1 n ×ˢ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n)).filter
    (fun t => t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2)

def occCount (S : Finset (Nat × Nat × Nat)) (x : Nat) : Nat :=
  (S.filter fun t => containsVar t x).card

def occursOnlyInThis (S : Finset (Nat × Nat × Nat)) (t : Nat × Nat × Nat) (x : Nat) : Prop :=
  containsVar t x ∧ occCount S x = 1

def removable (S : Finset (Nat × Nat × Nat)) (t : Nat × Nat × Nat) : Prop :=
  t ∈ S ∧
    (occursOnlyInThis S t t.1 ∨
      occursOnlyInThis S t t.2.1 ∨
      occursOnlyInThis S t t.2.2)

def BCE_Step (S S' : Finset (Nat × Nat × Nat)) : Prop :=
  ∃ t, removable S t ∧ S' = S.erase t

def BCE_ToFixpoint (S0 S' : Finset (Nat × Nat × Nat)) : Prop :=
  Relation.ReflTransGen BCE_Step S0 S' ∧
    ∀ t ∈ S',
      ¬ (occursOnlyInThis S' t t.1 ∨
        occursOnlyInThis S' t t.2.1 ∨
        occursOnlyInThis S' t t.2.2)

def satisfiesNotEqual (σ : Nat → Bool) (t : Nat × Nat × Nat) : Prop :=
  ¬ (σ t.1 = σ t.2.1 ∧ σ t.1 = σ t.2.2)

def satisfiesFormula (σ : Nat → Bool) (S : Finset (Nat × Nat × Nat)) : Prop :=
  ∀ t ∈ S, satisfiesNotEqual σ t

def varOccursIn (S : Finset (Nat × Nat × Nat)) (x : Nat) : Prop :=
  ∃ t ∈ S, containsVar t x

def claim_1 : Prop :=
  ∀ n, n = 7824 ∨ n = 7825 →
    (∃ S', BCE_ToFixpoint (pythConstraints n) S' ∧
      ∀ σ, satisfiesFormula σ S' →
        ∃ τ, satisfiesFormula τ (pythConstraints n) ∧
          ∀ x, varOccursIn S' x → τ x = σ x) ∧
    (∀ S t, t ∈ S → occCount S t.1 = 1 →
      occCount (S.erase t) t.2.1 + 1 = occCount S t.2.1 ∧
      occCount (S.erase t) t.2.2 + 1 = occCount S t.2.2 ∧
      ((occCount (S.erase t) t.2.1 = 1 ∨ occCount (S.erase t) t.2.2 = 1) →
        ∃ u, removable (S.erase t) u))

end Audit.A2535s7
