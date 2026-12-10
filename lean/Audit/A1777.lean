import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1777

def weakThree (k ab ac bc triple : Nat) : Prop :=
  k ≤ ab+ac+triple ∧ k ≤ ab+bc+triple ∧ k ≤ ac+bc+triple ∧
    2*k ≤ ab+ac+bc+2*triple

def threePacking (k ab ac bc : Nat) : Prop :=
  ∃ pairABAC pairABBC pairACBC : Nat,
    pairABAC+pairABBC+pairACBC = k ∧
      pairABAC+pairABBC ≤ ab ∧ pairABAC+pairACBC ≤ ac ∧
      pairABBC+pairACBC ≤ bc ∧
      (ab+ac+bc = 2*k →
        pairABAC+pairABBC = ab ∧ pairABAC+pairACBC = ac ∧ pairABBC+pairACBC = bc)

def claim_1 : Prop :=
  ∀ (k ab ac bc p q r : Nat), 1 ≤ k → weakThree k ab ac bc (p+q+r) →
    threePacking k (ab+p+q) (ac+p+r) (bc+q+r)

end Audit.A1777
