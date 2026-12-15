import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s48

def R1fun (p q j : ℕ) : ℚ :=
  - ((-1 : ℚ) ^ (j / p)) * (Nat.choose (q / p - 1) (j / p) : ℚ)

def R2fun (p q k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1), R1fun p q j

def Sfun (F : Type) [Field F] [DecidableEq F] (p q k : ℕ) (b : F) : ℚ :=
  ∑ i ∈ Finset.filter (fun i => (((i % p : ℕ) : F) = b)) (Finset.range (k + 1)), R1fun p q i

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q k : ℕ) (b : F),
    Nat.Prime p → CharP F p → Fintype.card F = q → p < q →
    R2fun p q k - (q : ℚ) * Sfun F p q k b ≤
      ((q : ℚ) - (p : ℚ)) * (Nat.choose (q / p - 1) (k / p) : ℚ)

end Audit.A3348s48
