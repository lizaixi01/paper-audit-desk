import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s13

noncomputable def l1Norm {H : Type} [AddCommGroup H] [Fintype H] (w : H → ℝ) : ℝ :=
  ∑ g : H, |w g|

noncomputable def l2Norm {H : Type} [AddCommGroup H] [Fintype H] (w : H → ℝ) : ℝ :=
  Real.sqrt (∑ g : H, |w g| ^ 2)

noncomputable def gammaIndicator {H : Type} [AddCommGroup H] [DecidableEq H]
    (Gamma : Finset H) (x : H) : ℝ :=
  if x ∈ Gamma then 1 else 0

noncomputable def additiveEnergy {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (w : H → ℝ) (Gamma : Finset H) (m : ℕ) : ℝ :=
  ∑ p : (Fin m → H) × (Fin m → H),
    (∏ i : Fin m, w (p.1 i)) * (∏ i : Fin m, w (p.2 i)) *
      gammaIndicator Gamma ((∑ i : Fin m, p.1 i) - (∑ i : Fin m, p.2 i))

def inSpan {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (Lambda : Finset H) (t : H) : Prop :=
  ∃ eps : H → ℤ,
    (∀ l : H, eps l = -1 ∨ eps l = 0 ∨ eps l = 1) ∧
    t = ∑ l ∈ Lambda, eps l • l

def coveredByGamma {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (Gamma : Finset H) (Delta : Finset H) (d : ℕ) : Prop :=
  ∃ Lambda : Finset H,
    Lambda.card ≤ d ∧
    ∀ s ∈ Delta, ∃ g1 ∈ Gamma, ∃ g2 ∈ Gamma, ∃ t : H,
      inSpan Lambda t ∧ s = g1 - g2 + t

def symmetricSet {H : Type} [AddCommGroup H] [DecidableEq H]
    (Gamma : Finset H) : Prop :=
  ∀ g ∈ Gamma, -g ∈ Gamma

def claim_1 : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H]
    (Gamma : Finset H) (w : H → ℝ) (m d n : ℕ),
    symmetricSet Gamma →
    (∀ g : H, 0 ≤ w g) →
    2 ≤ m →
    2 ≤ n →
    n ≤ d →
    (m : ℝ) ≤ (d : ℝ) / 4 →
    l2Norm w ≤ Real.sqrt (m : ℝ) * (d : ℝ)⁻¹ * l1Norm w →
    (∃ Delta : Finset H,
      (n : ℝ) / (d : ℝ) * l1Norm w ≤ ∑ g ∈ Delta, w g ∧
      coveredByGamma Gamma Delta (2 * d)) ∨
    additiveEnergy w Gamma m ≤
      (2 : ℝ) ^ (13 * m + 6 * n) * (m : ℝ) ^ (2 * m) *
        (d : ℝ) ^ (-(2 * m : ℤ)) * (l1Norm w) ^ (2 * m)

end Audit.A3491s13
