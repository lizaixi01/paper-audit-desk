import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3624s2

def starFamily (n r : ℕ) (x : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 n).powersetCard r).filter (fun A => x ∈ A)

def subfamilyAt (n r : ℕ) (A : Finset (Finset ℕ)) (x : ℕ) : Finset (Finset ℕ) :=
  A ∩ starFamily n r x

def inducedEdgeCount (A : Finset (Finset ℕ)) : ℕ :=
  (A.powersetCard 2).filter (fun s => ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ a ∩ b = ∅) |>.card

def claim_1 : Prop :=
  ∀ (n r : ℕ), r ≤ n →
    ∀ (A : Finset (Finset ℕ)), A ⊆ (Finset.Icc 1 n).powersetCard r →
      (inducedEdgeCount A : ℤ) ≥
        (Nat.choose A.card 2 : ℤ) -
          ∑ x ∈ Finset.Icc 1 n, (Nat.choose (subfamilyAt n r A x).card 2 : ℤ)

end Audit.A3624s2
