import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3624s2

def eKneser (F : Finset (Finset ℕ)) : ℕ :=
  (F.offDiag.filter (fun p => p.1 ∩ p.2 = ∅)).card / 2

def subfamilyCard (F : Finset (Finset ℕ)) (x : ℕ) : ℕ :=
  (F.filter (fun A => x ∈ A)).card

def claim_1 : Prop :=
  ∀ (n r : ℕ), r ≤ n →
    ∀ (F : Finset (Finset ℕ)), F ⊆ (Finset.Icc 1 n).powersetCard r →
      (eKneser F : ℤ) ≥ (Nat.choose F.card 2 : ℤ) -
        ∑ x ∈ Finset.Icc 1 n, (Nat.choose (subfamilyCard F x) 2 : ℤ)

end Audit.A3624s2
