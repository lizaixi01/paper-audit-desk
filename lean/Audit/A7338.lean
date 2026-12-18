import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7338

open scoped MatrixGroups

noncomputable def deltaN (N : ℕ) : ℝ :=
  if 4 ≤ N then 1 else if N = 1 then 1 / 4 else 1 / 2

noncomputable def Cexp (α : ℝ) : ℝ :=
  ∏ p ∈ Nat.primesBelow ⌈(2 : ℝ) ^ (1 / α)⌉₊,
    sSup { y : ℝ | ∃ j : ℕ, 1 ≤ j ∧ y = ((j : ℝ) + 1) / (p : ℝ) ^ ((j : ℝ) * α) }

def qform {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℚ) (x : Fin ℓ → ℤ) : ℚ :=
  (1 / 2) * ∑ i, ∑ j, (x i : ℚ) * A i j * (x j : ℚ)

noncomputable def cuspGcd (N δ : ℕ) [NeZero N]
    (c : CuspOrbits (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ))) : Prop :=
  ∃ g : SL(2, ℤ),
    cosetToCuspOrbit (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)) (QuotientGroup.mk g) = c ∧
      Nat.gcd (Int.natAbs (g 1 0)) N = δ

def claim_1 : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    (((CongruenceSubgroup.Gamma0 N).index : ℚ) =
        (N : ℚ) * ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℚ)) ∧
      ((CongruenceSubgroup.Gamma N).index : ℚ) =
        (N : ℚ) ^ 3 * ∏ p ∈ N.primeFactors, (1 - 1 / (p : ℚ) ^ 2) ∧
      ∀ L : ℕ, L ∣ N →
        (((CongruenceSubgroup.Gamma0 N) ⊓ (CongruenceSubgroup.Gamma1 L)).index : ℚ) =
          (N : ℚ) * (Nat.totient L : ℚ) * ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℚ)))

def claim_2 : Prop :=
  ∀ (N : ℕ) [NeZero N] (δ : ℕ), δ ∣ N →
    Nat.card { c : CuspOrbits (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)) // cuspGcd N δ c } =
      Nat.totient (N / δ) * Nat.totient δ * (N / δ)

def claim_3 : Prop :=
  ∀ k N : ℕ, 1 ≤ N →
    (∑' n : ℕ, ((n : ℝ) + 1) ^ k * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1)) / N) ≤
        (Nat.factorial k : ℝ) / (1 - Real.exp (-(2 * Real.pi) / N)) ^ (k + 1)) ∧
      (∑' n : ℕ, ((n : ℝ) + 1) ^ k * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1)) / N) ≤
        (Nat.factorial k : ℝ) / (deltaN N * Real.pi) ^ (k + 1) * (N : ℝ) ^ (k + 1))

def claim_4 : Prop :=
  (∀ (α : ℝ) (N : ℕ), 0 < α → 1 ≤ N →
      (N.divisors.card : ℝ) ≤ Cexp α * (N : ℝ) ^ α) ∧
    Cexp (1 / 10) < 4.175 * 10 ^ 10 ∧
    Cexp (1 / 15) < 2.751 * 10 ^ 120

def claim_5 : Prop :=
  ∀ (ℓ : ℕ) (A : Matrix (Fin ℓ) (Fin ℓ) ℚ) (M : ℕ) (r : Fin ℓ → ℤ) (n : ℝ),
    1 ≤ ℓ → A.PosDef → 1 ≤ M → 0 ≤ n →
    (Nat.card { x : Fin ℓ → ℤ // (qform A x : ℝ) ≤ n ∧ ∀ i, ((x i : ZMod M) = (r i : ZMod M)) } : ℝ) ≤
      (((2 : ℝ) / (M : ℝ) + 1) ^ ℓ * (2 * n) ^ ((ℓ : ℝ) / 2)) / Real.sqrt (A.det : ℝ) +
        (ℓ : ℝ) * ((2 : ℝ) / (M : ℝ) + 1) ^ (ℓ - 1) * n ^ ((ℓ - 1) / 2)

end Audit.A7338
