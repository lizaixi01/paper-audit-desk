import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Function

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11188s5

open scoped RealInnerProductSpace
abbrev V175 (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

noncomputable def q175 (h : V175 d → ℝ) (L : ℝ) (z t : V175 d) : ℝ :=
  L / 2 * ‖t-z‖ ^ 2 + h t

def sub175 (S : Set (V175 d)) (h : V175 d → ℝ) (ε : ℝ) (x u : V175 d) : Prop :=
  ∀ t ∈ S, ⟪u,t-x⟫ - ε ≤ h t - h x

def claim_1 : Prop :=
  ∀ (d : ℕ) (S : Set (V175 d)) (g h : V175 d → ℝ) (G : V175 d → V175 d)
    (L : ℝ) (xopt y x e : V175 d) (ε : ℝ),
    0 < L → ConvexOn ℝ Set.univ g → (∀ t, HasGradientAt g (G t) t) →
    (∀ t v, ‖G t-G v‖ ≤ L * ‖t-v‖) →
    S.Nonempty → ConvexOn ℝ S h → (∀ a : ℝ, IsClosed {t | t ∈ S ∧ h t ≤ a}) →
    xopt ∈ S → (∀ t ∈ S, g xopt + h xopt ≤ g t + h t) →
    0 ≤ ε → x ∈ S →
    (let z := y - (1/L) • (G y + e)
     ∃ w ∈ S, (∀ t ∈ S, q175 h L z w ≤ q175 h L z t) ∧
       q175 h L z x ≤ ε + q175 h L z w) →
    ∃ f : V175 d, ‖f‖ ≤ Real.sqrt (2*ε/L) ∧
      sub175 S h ε x (L • (y - x - (1/L) • (G y + e) - f))

end Audit.A11188s5
