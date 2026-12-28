import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10644

-- Algorithm 1. Index t represents round t+1 of the paper.
-- Function values outside X are irrelevant. The supplied gradients are
-- derivatives on X and have to satisfy both of the printed inequalities.
-- [REPAIR] IMPLICIT_GUARD. The real square root requires a nonnegative
-- radicand, explicitly deduced from the parameter conditions in Appendix B.
def ogdRun {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : ℕ) (X : Set E) (f : ℕ → E → ℝ) (g : ℕ → E → E)
    (x u z : ℕ → E) (μ L γ h : ℝ) : Prop :=
  0 < T ∧ Convex ℝ X ∧ x 0 ∈ X ∧ 0 < μ ∧ 0 ≤ L ∧ 0 < γ ∧ L ≤ γ ∧
  0 < h ∧ h ≤ 1 ∧ 0 ≤ 1 - h * μ / γ ∧
  ∀ t < T, x t ∈ X ∧ u t ∈ X ∧ (∀ y ∈ X, f t (u t) ≤ f t y) ∧
    (∀ y ∈ X, HasGradientWithinAt (f t) (g t y) X y ∧
      ∀ v ∈ X, f t y + inner ℝ (g t y) (v - y) + (μ / 2) * ‖v - y‖ ^ 2 ≤ f t v ∧
        ‖g t y - g t v‖ ≤ L * ‖y - v‖) ∧
    z t ∈ X ∧
    (∀ v ∈ X, ‖z t - (x t - (1 / γ) • g t (x t))‖ ≤
      ‖v - (x t - (1 / γ) • g t (x t))‖) ∧
    x (t+1) = x t + h • (z t - x t)

noncomputable def variationOGD {E : Type} [NormedAddCommGroup E]
    (T : ℕ) (u : ℕ → E) : ℝ :=
  ∑ t ∈ Finset.range (T-1), ‖u (t+1) - u t‖

noncomputable def coeffOne {E : Type} [NormedAddCommGroup E]
    (T : ℕ) (x u : ℕ → E) (ρ : ℝ) : ℝ :=
  (‖x 0 - u 0‖ - ρ * ‖x (T-1) - u (T-1)‖) / (1 - ρ)

noncomputable def coeffTwo (ρ : ℝ) : ℝ := 1 / (1 - ρ)

-- Theorem 1, equations (15) and (16), in the order printed in the statement.
-- [REPAIR] IMPLICIT_GUARD. ogdRun requires the real radicand of (14) to be nonnegative.
def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    (T : ℕ) (X : Set E) (f : ℕ → E → ℝ) (g : ℕ → E → E)
    (x u z : ℕ → E) (μ L γ h : ℝ),
    ogdRun T X f g x u z μ L γ h →
    let ρ := Real.sqrt (1 - h * μ / γ)
    (∑ t ∈ Finset.range T, ‖x t - u t‖) ≤
      coeffOne T x u ρ * variationOGD T u + coeffTwo ρ

-- Corollary 1, (17). Only the assumptions of Theorem 1 are inherited.
-- [REPAIR] IMPLICIT_GUARD. ogdRun requires the real radicand of (14) to be nonnegative.
def claim_2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    (T : ℕ) (X : Set E) (f : ℕ → E → ℝ) (g : ℕ → E → E)
    (x u z : ℕ → E) (μ L γ h G : ℝ),
    ogdRun T X f g x u z μ L γ h →
    0 < G → (∀ t < T, ∀ v ∈ X, ‖g t v‖ ≤ G) →
    let ρ := Real.sqrt (1 - h * μ / γ)
    (∑ t ∈ Finset.range T, f t (x t)) - (∑ t ∈ Finset.range T, f t (u t)) ≤
      G * coeffOne T x u ρ * variationOGD T u + G * coeffTwo ρ

noncomputable def plays (t : ℕ) : ℝ := if t = 0 then 8 else if t = 1 then 2 else 1/2
noncomputable def quadLoss (_ : ℕ) (v : ℝ) : ℝ := (1/2 : ℝ) * v^2

theorem legalRun :
    ogdRun 2 (Set.Icc (0 : ℝ) 8) quadLoss (fun _ v => v)
      plays (fun _ => 0) (fun _ => 0) 1 1 1 (3/4) := by
  refine ⟨by decide, convex_Icc _ _, by norm_num [plays], by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro t ht
  refine ⟨?_, by norm_num, ?_, ?_, by norm_num, ?_, ?_⟩
  · interval_cases t <;> norm_num [plays]
  · intro y _
    unfold quadLoss
    nlinarith [sq_nonneg y]
  · intro y _
    constructor
    · have hd : HasDerivAt (quadLoss t) y y := by
        have a := ((hasDerivAt_id' y).pow 2).const_mul (1/2 : ℝ)
        have b : (1 / 2 : ℝ) * ((2 : ℕ) * y ^ (2 - 1 : ℕ) * 1) = y := by
          norm_num
          ring
        rw [b] at a
        exact a
      have hg : HasGradientAt (quadLoss t) y y := by simpa using hd.hasGradientAt
      exact hasGradientWithinAt_iff_hasFDerivWithinAt.mpr
        hg.hasFDerivAt.hasFDerivWithinAt
    · intro v _
      constructor
      · have real_conj : starRingEnd ℝ y = y := by simp
        simp only [quadLoss, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, real_conj]
        exact le_of_eq (by ring)
      · simp
  · intro v _
    simp
  · interval_cases t <;> norm_num [plays]

theorem halfRate : Real.sqrt (1 - (3/4 : ℝ) * 1 / 1) = 1/2 := by
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
  norm_num

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have bad := h ℝ 2 (Set.Icc 0 8) quadLoss (fun _ v => v)
    plays (fun _ => 0) (fun _ => 0) 1 1 1 (3/4) legalRun
  dsimp only at bad
  rw [halfRate] at bad
  norm_num [coeffOne, coeffTwo, variationOGD, Finset.sum_range_succ,
    plays, Real.norm_eq_abs, abs_of_nonneg] at bad

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have bound : ∀ _t < (2 : ℕ), ∀ v ∈ Set.Icc (0 : ℝ) 8, ‖v‖ ≤ 8 := by
    intro t ht v hv
    rw [Real.norm_eq_abs, abs_of_nonneg hv.1]
    exact hv.2
  have bad := h ℝ 2 (Set.Icc 0 8) quadLoss (fun _ v => v)
    plays (fun _ => 0) (fun _ => 0) 1 1 1 (3/4) 8 legalRun (by norm_num) bound
  dsimp only at bad
  rw [halfRate] at bad
  norm_num [coeffOne, coeffTwo, variationOGD, Finset.sum_range_succ,
    plays, quadLoss, Real.norm_eq_abs, abs_of_nonneg] at bad

end Audit.A10644
