import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s29

noncomputable def fallingFactorial (x : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (x - (j : ℝ))

noncomputable def binomialReal (x : ℝ) (k : ℕ) : ℝ :=
  fallingFactorial x k / (k.factorial : ℝ)

noncomputable def R1 (p q k : ℕ) : ℝ :=
  -((-1 : ℝ) ^ (k / p)) * binomialReal ((q : ℝ) / (p : ℝ) - 1) (k / p)

noncomputable def SDef {F : Type*} [Field F] (p q : ℕ) (k : ℤ) (b : F) : ℝ :=
  letI : DecidableEq F := Classical.decEq F
  ∑ i ∈ Finset.range (Int.toNat k + 1), if (i : ℤ) ≤ k ∧ ((i : F) = b) then R1 p q i else 0

def claim_1 : Prop :=
  ∀ (p : ℕ), Nat.Prime p → ∀ (F : Type*) [Field F] [Fintype F] [CharP F p],
    (∃ m : ℕ, 0 < m ∧ Fintype.card F = p ^ m) →
    ∀ (k : ℤ), 0 ≤ k → ∀ (b : F),
      SDef p (Fintype.card F) k b ≤
        binomialReal ((Fintype.card F : ℝ) / (p : ℝ) - 2) (Int.toNat k / p)

end Audit.A3348s29
