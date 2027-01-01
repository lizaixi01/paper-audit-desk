import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s36

noncomputable def rOf (s : ℝ) : ℝ :=
  (1 : ℝ) / s - (1 : ℝ) / 2

noncomputable def tailL1 {p : ℕ} (β : Fin p → ℝ) (e : Fin p ≃ Fin p) (S : ℕ) : ℝ :=
  ∑ k : Fin p, if S ≤ k.1 then |β (e k)| else 0

noncomputable def claim_1 : Prop :=
  ∀ (p : ℕ), 1 ≤ p →
  ∀ (s : ℝ), 0 < s → s ≤ 1 →
  ∃ C : ℝ, 0 < C ∧
  ∀ (R : ℝ), 0 < R →
  ∀ (β : Fin p → ℝ) (e : Fin p ≃ Fin p) (S : ℕ),
    1 ≤ S → S ≤ p →
    (∀ i j : Fin p, i ≤ j → |β (e i)| ≥ |β (e j)|) →
    (∀ k : Fin p,
      |β (e k)| ≤
        R * Real.rpow ((k.1 + 1 : ℕ) : ℝ) (-(1 / s))) →
    tailL1 β e S * Real.rpow (S : ℝ) (-((1 : ℝ) / 2)) ≤
      C * R * Real.rpow (S : ℝ) (-(rOf s))

end Audit.A10232s36
