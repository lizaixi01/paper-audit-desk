import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9016

def printedGammaCondition (N : ℕ) (a b c d : ℤ) : Prop :=
  (N : ℤ) ∣ a - 1 ∧ (N : ℤ) ∣ d - 1 ∧ (N : ℤ) ∣ c ∧ (N : ℤ) ∣ d

def qform {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℚ) (x : Fin ℓ → ℤ) : ℚ :=
  (1 / 2) * ∑ i, ∑ j, (x i : ℚ) * A i j * (x j : ℚ)

def claim_1 : Prop :=
  (∀ N : ℕ, 1 < N → ¬ ∃ a b c d : ℤ, printedGammaCondition N a b c d) ∧
    ∀ N : ℕ, 1 ≤ N →
      (((CongruenceSubgroup.Gamma0 N).index : ℚ) =
          (N : ℚ) * ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℚ)) ∧
        ∀ L : ℕ, L ∣ N →
          (((CongruenceSubgroup.Gamma0 N) ⊓ (CongruenceSubgroup.Gamma1 L)).index : ℚ) =
            (N : ℚ) * (Nat.totient L : ℚ) * ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℚ)))

def claim_2 : Prop :=
  ∀ N : ℕ, 1 < N → ∀ δ : ℕ, δ ∣ N →
    ¬ ∃ a b c d : ℤ, printedGammaCondition N a b c d

def claim_3 : Prop :=
  ∀ (ℓ : ℕ) (A : Matrix (Fin ℓ) (Fin ℓ) ℚ) (M : ℕ) (r : Fin ℓ → ℤ) (n : ℝ),
    1 ≤ ℓ → A.PosDef → 1 ≤ M → 0 ≤ n →
    (Nat.card { x : Fin ℓ → ℤ // (qform A x : ℝ) ≤ n ∧ ∀ i, ((x i : ZMod M) = (r i : ZMod M)) } : ℝ) ≤
      (((2 : ℝ) / (M : ℝ) + 1) ^ ℓ * (2 * n) ^ ((ℓ : ℝ) / 2)) / Real.sqrt (A.det : ℝ) +
        (ℓ : ℝ) * ((2 : ℝ) / (M : ℝ) + 1) ^ (ℓ - 1) * Real.rpow n (((ℓ : ℝ) - 1) / 2)

end Audit.A9016
