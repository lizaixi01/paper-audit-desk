import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3837s65

def FinitelySupported (ρ : ℕ → ℚ) : Prop :=
  {i | ρ i ≠ 0}.Finite

noncomputable def supportIndexMin (ρ : ℕ → ℚ) : ℤ :=
  letI : Decidable (∃ i, ρ i ≠ 0) := Classical.propDecidable _
  if h : ∃ i, ρ i ≠ 0 then ((sInf {i | ρ i ≠ 0} : ℕ) : ℤ) else -1

noncomputable def supportIndexMax (ρ : ℕ → ℚ) : ℤ :=
  letI : Decidable (∃ i, ρ i ≠ 0) := Classical.propDecidable _
  if h : ∃ i, ρ i ≠ 0 then ((sSup {i | ρ i ≠ 0} : ℕ) : ℤ) else -1

def basisSequence (i : ℕ) : ℕ → ℚ :=
  fun j => if j = i then 1 else 0

def completeBipartitePolynomial (a b : ℕ) (lam : ℝ) : ℝ :=
  (1 + lam) ^ a + (1 + lam) ^ b - 1

def claim_1 : Prop :=
  ∃ fmax : (ℕ → ℚ) → ℝ → ℝ,
    ∀ ρ : ℕ → ℚ, FinitelySupported ρ → (∀ i, 0 ≤ ρ i) →
      ∀ lam : ℝ, 0 < lam →
        let δ := supportIndexMin ρ
        let Δ := supportIndexMax ρ
        (δ = -1 → fmax ρ lam = Real.rpow 2 (ρ 0 : ℝ)) ∧
        (δ ≠ -1 →
          (δ : ℚ) * ρ δ.toNat ≤ (Δ : ℚ) * ρ Δ.toNat →
          fmax ρ lam =
            Real.rpow (completeBipartitePolynomial δ.toNat Δ.toNat lam)
              ((ρ δ.toNat : ℝ) / (Δ : ℝ)) *
            fmax (fun i => ρ i
              - ρ δ.toNat * basisSequence δ.toNat i
              - ((δ.toNat : ℚ) / (Δ.toNat : ℚ)) * ρ δ.toNat *
                basisSequence Δ.toNat i) lam) ∧
        (δ ≠ -1 →
          (Δ : ℚ) * ρ Δ.toNat ≤ (δ : ℚ) * ρ δ.toNat →
          fmax ρ lam =
            Real.rpow (completeBipartitePolynomial δ.toNat Δ.toNat lam)
              ((ρ Δ.toNat : ℝ) / (δ : ℝ)) *
            fmax (fun i => ρ i
              - ((Δ.toNat : ℚ) / (δ.toNat : ℚ)) * ρ Δ.toNat *
                basisSequence δ.toNat i
              - ρ Δ.toNat * basisSequence Δ.toNat i) lam)

end Audit.A3837s65
