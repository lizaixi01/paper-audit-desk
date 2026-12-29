import Audit.A3728
import Audit.A3728s24
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Linear

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10777

open Filter Topology
private theorem linearGradient {d : ℕ} (a x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y => (InnerProductSpace.toDual ℝ _ a) y) x = a := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ _ a).hasFDerivAt

open Audit.A3728 Audit.A3728s24

private theorem realizePair {d : ℕ} (g : ClientVector d → ClientVector d)
    (z x : ClientVector d) :
    ∃ F : ClientVector d → ℝ, gradient F z = g z ∧ gradient F x = g x := by
  classical
  by_cases h : z = x
  · subst x
    exact ⟨fun y => (InnerProductSpace.toDual ℝ _ (g z)) y, linearGradient _ _,linearGradient _ _⟩
  obtain ⟨s,t,hs,ht,dis⟩ := t2_separation_nhds h
  let F : ClientVector d → ℝ := fun y =>
    if y ∈ s then InnerProductSpace.toDual ℝ _ (g z) y
    else InnerProductSpace.toDual ℝ _ (g x) y
  refine ⟨F,?_,?_⟩
  · have eq : F =ᶠ[𝓝 z] fun y => InnerProductSpace.toDual ℝ _ (g z) y := by
      filter_upwards [hs] with y hy using if_pos hy
    exact eq.gradient_eq.trans (linearGradient _ _)
  · have eq : F =ᶠ[𝓝 x] fun y => InnerProductSpace.toDual ℝ _ (g x) y := by
      filter_upwards [ht] with y hy using if_neg (fun hy' => Set.disjoint_left.mp dis hy' hy)
    exact eq.gradient_eq.trans (linearGradient _ _)

theorem solution : Audit.A3728.claim_24 ↔ Audit.A3728s24.claim_1 := by
  constructor
  · intro h d N F μ γ w u t k good
    exact h d (gradient (F k)) μ γ (w t) (u (t+1) k) good
  · intro h d g μ γ z x good
    obtain ⟨F,hz,hx⟩ := realizePair g z x
    have test : IsGammaInexact F μ γ z x := by
      simpa only [IsGammaInexact,localResidual,hx,hz] using
        (show 0 ≤ γ ∧ γ ≤ 1 ∧ ‖g x + μ • (x-z)‖ ≤ γ * ‖g z + μ • (z-z)‖ from good)
    obtain ⟨e,he,hb⟩ := h d 1 (fun _ => F) μ γ (fun _ => z) (fun _ _ => x) 0 0 test
    refine ⟨e,?_,?_⟩
    · simpa only [localResidual,hx] using he
    · simpa only [hz] using hb

end Sub.S10777
