import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s31

def closedSegment {d : ℕ}
    (a b : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • a + t • b}

def IsLocalLipschitzConstant {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (a b : EuclideanSpace ℝ (Fin d)) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
    x ∈ closedSegment a b → y ∈ closedSegment a b →
      |f x - f y| ≤ C * ‖x - y‖

def IsLeastLocalLipschitzConstant {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (a b : EuclideanSpace ℝ (Fin d)) (C : ℝ) : Prop :=
  IsLocalLipschitzConstant f a b C ∧
    ∀ D : ℝ, IsLocalLipschitzConstant f a b D → C ≤ D

noncomputable def SmoothWithConst {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ Differentiable ℝ f ∧
    ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖

noncomputable def globalObjective {d N : ℕ} (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin N, p k * F k w

noncomputable def proxObjective {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (wt w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  F w + (μ / 2) * ‖w - wt‖ ^ 2

noncomputable def InexactSolution {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (μ γ : ℝ)
    (wt w : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖fderiv ℝ (fun x => proxObjective F μ wt x) w‖ ≤
    γ * ‖fderiv ℝ (fun x => proxObjective F μ wt x) wt‖

noncomputable def aggregate {d N : ℕ} (K : ℕ) (S : Finset (Fin N))
    (wLocal : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (K : ℝ)) • ∑ k ∈ S, wLocal k

noncomputable def weightedAggregate {d N : ℕ} (p : Fin N → ℝ)
    (wLocal : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ k : Fin N, p k • wLocal k

noncomputable def gradNorm {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖fderiv ℝ f w‖

noncomputable def claim_1 : Prop :=
  ∀ (d N K : ℕ) (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L μ γ : ℝ) (wt : EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin N))
    (wLocal : Fin N → EuclideanSpace ℝ (Fin d)),
    0 < K →
    S.card = K →
    (∀ k : Fin N, 0 ≤ p k) →
    (∑ k : Fin N, p k = 1) →
    (∀ k : Fin N, SmoothWithConst (F k) L) →
    (0 ≤ γ ∧ γ ≤ 1) →
    (∀ k : Fin N, InexactSolution (F k) μ γ wt (wLocal k)) →
    let f := globalObjective p F
    let wNext := aggregate K S wLocal
    let wBar := weightedAggregate p wLocal
    ∃ L0 : ℝ,
      IsLeastLocalLipschitzConstant f wNext wBar L0 ∧
      f wNext ≤ f wBar + L0 * ‖wNext - wBar‖ ∧
      L0 ≤ gradNorm f wt + L * max ‖wBar - wt‖ ‖wNext - wt‖ ∧
      gradNorm f wt + L * max ‖wBar - wt‖ ‖wNext - wt‖ ≤
        gradNorm f wt + L * (‖wBar - wt‖ + ‖wNext - wt‖)

end Audit.A3728s31
