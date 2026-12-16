import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s66

noncomputable def deltaOf (ρ : ℕ →₀ ℚ) : ℤ :=
  if h : ρ.support.Nonempty then (ρ.support.min' h : ℤ) else -1

noncomputable def DeltaOf (ρ : ℕ →₀ ℚ) : ℤ :=
  if h : ρ.support.Nonempty then (ρ.support.max' h : ℤ) else -1

noncomputable def eOf (i : ℕ) : ℕ →₀ ℚ :=
  Finsupp.single i 1

noncomputable def PKab (a b : ℕ) (lam : ℝ) : ℝ :=
  (1 + lam) ^ a + (1 + lam) ^ b - 1

noncomputable def upd1 (ρ : ℕ →₀ ℚ) : ℕ →₀ ℚ :=
  ρ - (ρ (deltaOf ρ).toNat) • eOf (deltaOf ρ).toNat
    - (((deltaOf ρ : ℚ) / (DeltaOf ρ : ℚ)) * ρ (deltaOf ρ).toNat) • eOf (DeltaOf ρ).toNat

noncomputable def upd2 (ρ : ℕ →₀ ℚ) : ℕ →₀ ℚ :=
  ρ - (((DeltaOf ρ : ℚ) / (deltaOf ρ : ℚ)) * ρ (DeltaOf ρ).toNat) • eOf (deltaOf ρ).toNat
    - (ρ (DeltaOf ρ).toNat) • eOf (DeltaOf ρ).toNat

noncomputable def updStep (ρ : ℕ →₀ ℚ) : ℕ →₀ ℚ :=
  if deltaOf ρ = -1 then ρ
  else if (deltaOf ρ : ℚ) * ρ (deltaOf ρ).toNat ≤ (DeltaOf ρ : ℚ) * ρ (DeltaOf ρ).toNat then upd1 ρ
  else upd2 ρ

noncomputable def fmaxFuel : ℕ → (ℕ →₀ ℚ) → ℝ → ℝ
  | 0, _, _ => 1
  | n + 1, ρ, lam =>
      if deltaOf ρ = -1 then
        (2 : ℝ) ^ (ρ 0 : ℝ)
      else if (deltaOf ρ : ℚ) * ρ (deltaOf ρ).toNat ≤ (DeltaOf ρ : ℚ) * ρ (DeltaOf ρ).toNat then
        (PKab (deltaOf ρ).toNat (DeltaOf ρ).toNat lam) ^ ((ρ (deltaOf ρ).toNat : ℝ) / (DeltaOf ρ : ℝ))
          * fmaxFuel n (upd1 ρ) lam
      else
        (PKab (deltaOf ρ).toNat (DeltaOf ρ).toNat lam) ^ ((ρ (DeltaOf ρ).toNat : ℝ) / (deltaOf ρ : ℝ))
          * fmaxFuel n (upd2 ρ) lam

noncomputable def fmax (ρ : ℕ →₀ ℚ) (lam : ℝ) : ℝ :=
  fmaxFuel ρ.support.card ρ lam

noncomputable def claim_1 : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ ρ : ℕ →₀ ℚ, (∀ i : ℕ, 0 ≤ ρ i) →
    (deltaOf ρ = -1 → fmax ρ lam = (2 : ℝ) ^ (ρ 0 : ℝ)) ∧
    ((deltaOf ρ ≠ -1 ∧ (deltaOf ρ : ℚ) * ρ (deltaOf ρ).toNat ≤ (DeltaOf ρ : ℚ) * ρ (DeltaOf ρ).toNat) →
      fmax ρ lam =
        (PKab (deltaOf ρ).toNat (DeltaOf ρ).toNat lam) ^ ((ρ (deltaOf ρ).toNat : ℝ) / (DeltaOf ρ : ℝ))
          * fmax (upd1 ρ) lam ∧
      (upd1 ρ).support ⊂ ρ.support) ∧
    ((deltaOf ρ ≠ -1 ∧ (DeltaOf ρ : ℚ) * ρ (DeltaOf ρ).toNat ≤ (deltaOf ρ : ℚ) * ρ (deltaOf ρ).toNat) →
      fmax ρ lam =
        (PKab (deltaOf ρ).toNat (DeltaOf ρ).toNat lam) ^ ((ρ (DeltaOf ρ).toNat : ℝ) / (deltaOf ρ : ℝ))
          * fmax (upd2 ρ) lam ∧
      (upd2 ρ).support ⊂ ρ.support) ∧
    ∃ N : ℕ, deltaOf (updStep^[N] ρ) = -1

end Audit.A3789s66
