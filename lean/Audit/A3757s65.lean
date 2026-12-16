import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3757s65

noncomputable def bigDelta (ρ : ℕ →₀ ℚ) : ℤ :=
  if h : ρ.support.Nonempty then (ρ.support.max' h : ℤ) else -1

noncomputable def smallDelta (ρ : ℕ →₀ ℚ) : ℤ :=
  if h : ρ.support.Nonempty then (ρ.support.min' h : ℤ) else -1

noncomputable def eSeq (i : ℕ) : ℕ →₀ ℚ :=
  Finsupp.single i 1

noncomputable def PK (a b : ℕ) (lam : ℝ) : ℝ :=
  (1 + lam) ^ a + (1 + lam) ^ b - 1

noncomputable def fmaxAux : ℕ → (ℕ →₀ ℚ) → ℝ → ℝ
  | 0, ρ, lam => (2 : ℝ) ^ ((ρ 0 : ℚ) : ℝ)
  | n + 1, ρ, lam =>
      if smallDelta ρ = -1 then
        (2 : ℝ) ^ ((ρ 0 : ℚ) : ℝ)
      else if (smallDelta ρ : ℚ) * ρ (smallDelta ρ).toNat ≤ (bigDelta ρ : ℚ) * ρ (bigDelta ρ).toNat then
        PK (smallDelta ρ).toNat (bigDelta ρ).toNat lam ^ (((ρ (smallDelta ρ).toNat : ℚ) : ℝ) / (bigDelta ρ : ℝ)) *
          fmaxAux n (ρ - (ρ (smallDelta ρ).toNat) • eSeq (smallDelta ρ).toNat - (((smallDelta ρ : ℚ) / (bigDelta ρ : ℚ)) * ρ (smallDelta ρ).toNat) • eSeq (bigDelta ρ).toNat) lam
      else
        PK (smallDelta ρ).toNat (bigDelta ρ).toNat lam ^ (((ρ (bigDelta ρ).toNat : ℚ) : ℝ) / (smallDelta ρ : ℝ)) *
          fmaxAux n (ρ - (((bigDelta ρ : ℚ) / (smallDelta ρ : ℚ)) * ρ (bigDelta ρ).toNat) • eSeq (smallDelta ρ).toNat - (ρ (bigDelta ρ).toNat) • eSeq (bigDelta ρ).toNat) lam

noncomputable def fmax (ρ : ℕ →₀ ℚ) (lam : ℝ) : ℝ :=
  fmaxAux (ρ.support.card + 1) ρ lam

def claim_1 : Prop :=
  ∀ (ρ : ℕ →₀ ℚ) (lam : ℝ),
    0 < lam →
    (∀ i : ℕ, 0 ≤ ρ i) →
    (smallDelta ρ = -1 → fmax ρ lam = (2 : ℝ) ^ ((ρ 0 : ℚ) : ℝ)) ∧
    (smallDelta ρ ≠ -1 ∧ (smallDelta ρ : ℚ) * ρ (smallDelta ρ).toNat ≤ (bigDelta ρ : ℚ) * ρ (bigDelta ρ).toNat →
      fmax ρ lam =
        PK (smallDelta ρ).toNat (bigDelta ρ).toNat lam ^ (((ρ (smallDelta ρ).toNat : ℚ) : ℝ) / (bigDelta ρ : ℝ)) *
          fmax (ρ - (ρ (smallDelta ρ).toNat) • eSeq (smallDelta ρ).toNat - (((smallDelta ρ : ℚ) / (bigDelta ρ : ℚ)) * ρ (smallDelta ρ).toNat) • eSeq (bigDelta ρ).toNat) lam) ∧
    (smallDelta ρ ≠ -1 ∧ (bigDelta ρ : ℚ) * ρ (bigDelta ρ).toNat ≤ (smallDelta ρ : ℚ) * ρ (smallDelta ρ).toNat →
      fmax ρ lam =
        PK (smallDelta ρ).toNat (bigDelta ρ).toNat lam ^ (((ρ (bigDelta ρ).toNat : ℚ) : ℝ) / (smallDelta ρ : ℝ)) *
          fmax (ρ - (((bigDelta ρ : ℚ) / (smallDelta ρ : ℚ)) * ρ (bigDelta ρ).toNat) • eSeq (smallDelta ρ).toNat - (ρ (bigDelta ρ).toNat) • eSeq (bigDelta ρ).toNat) lam)

end Audit.A3757s65
