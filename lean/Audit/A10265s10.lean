import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s10

noncomputable def modeDot {N : Nat} (x y : Fin N → ℝ) : ℝ :=
  Finset.univ.sum (fun i : Fin N => x i * y i)

noncomputable def modeVelocityA {M N2 : Nat} (tau : ℝ) (s : Fin M → ℝ)
    (a b : Fin M → Fin N2 → ℝ) (alpha : Fin M) : Fin N2 → ℝ :=
  (1 / tau) • ((s alpha - modeDot (a alpha) (b alpha)) • b alpha
    - Finset.univ.sum (fun gamma : Fin M =>
        if gamma = alpha then (0 : Fin N2 → ℝ)
        else (modeDot (a alpha) (b gamma)) • b gamma))

noncomputable def modeVelocityB {M N2 : Nat} (tau : ℝ) (s : Fin M → ℝ)
    (a b : Fin M → Fin N2 → ℝ) (alpha : Fin M) : Fin N2 → ℝ :=
  (1 / tau) • ((s alpha - modeDot (a alpha) (b alpha)) • a alpha
    - Finset.univ.sum (fun gamma : Fin M =>
        if gamma = alpha then (0 : Fin N2 → ℝ)
        else (modeDot (b alpha) (a gamma)) • a gamma))

def IsModeFixedPoint {M N2 : Nat} (tau : ℝ) (s : Fin M → ℝ)
    (a b : Fin M → Fin N2 → ℝ) : Prop :=
  (∀ alpha : Fin M, modeVelocityA tau s a b alpha = 0) ∧
  (∀ alpha : Fin M, modeVelocityB tau s a b alpha = 0)

def claim_1 : Prop :=
  ∀ (N1 N2 N3 : Nat), 0 < N1 → 0 < N2 → 0 < N3 →
  ∀ (tau : ℝ), 0 < tau →
  ∀ (s : Fin (max N1 N3) → ℝ)
    (a b : Fin (max N1 N3) → Fin N2 → ℝ),
    (∀ alpha : Fin (max N1 N3), 0 ≤ s alpha) →
    (∀ alpha beta : Fin (max N1 N3), alpha.val ≤ beta.val → s beta ≤ s alpha) →
    (∀ alpha : Fin (max N1 N3), (N1 ≤ alpha.val ∨ N3 ≤ alpha.val) → s alpha = 0) →
    (∀ alpha : Fin (max N1 N3), N1 ≤ alpha.val → a alpha = 0) →
    (∀ alpha : Fin (max N1 N3), N3 ≤ alpha.val → b alpha = 0) →
    IsModeFixedPoint tau s a b →
    ∀ alpha : Fin (max N1 N3), s alpha = 0 → a alpha = 0 ∧ b alpha = 0

end Audit.A10265s10
