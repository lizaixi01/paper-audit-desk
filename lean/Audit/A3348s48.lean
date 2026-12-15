import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s48

def R1fun (p q k : ℕ) : ℤ :=
  -(((-1 : ℤ) ^ (k / p)) * (Nat.choose (q / p - 1) (k / p) : ℤ))

def R2fun (p q k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), R1fun p q j

noncomputable def Sfun (F : Type) [Field F] (p q k : ℕ) (b : F) : ℤ := by
  letI : DecidableEq F := Classical.decEq F
  exact ∑ i ∈ Finset.range (k + 1), if ((i : F) = b) then R1fun p q i else 0

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k : ℕ) (b : F),
    Nat.Prime (ringChar F) →
    ringChar F ∣ Fintype.card F →
    ringChar F < Fintype.card F →
    (Fintype.card F : ℤ) * Sfun F (ringChar F) (Fintype.card F) k b -
        R2fun (ringChar F) (Fintype.card F) k ≤
      ((Fintype.card F : ℤ) - (ringChar F : ℤ)) *
        (Nat.choose (Fintype.card F / ringChar F - 1) (k / ringChar F) : ℤ)

end Audit.A3348s48
