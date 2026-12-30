import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11188s3

open scoped RealInnerProductSpace
open Finset
abbrev Vec1 (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

noncomputable def prox1 (h : Vec1 d → ℝ) (L : ℝ) (y z : Vec1 d) :=
  L / 2 * ‖z-y‖ ^ 2 + h z

def step1 (S : Set (Vec1 d)) (h : Vec1 d → ℝ) (G : Vec1 d → Vec1 d)
    (L : ℝ) (x v e : Vec1 d) (ε : ℝ) : Prop :=
  let y := x - (1/L) • (G x + e)
  0 ≤ ε ∧ v ∈ S ∧ ∃ z ∈ S, (∀ w ∈ S, prox1 h L y z ≤ prox1 h L y w) ∧
    prox1 h L y v ≤ ε + prox1 h L y z

noncomputable def look4 (u : ℕ → Vec1 d) (a : ℝ) (i : ℕ) : Vec1 d :=
  u i + ((1-a)/(1+a)) • (u i - u (i-1))

noncomputable def A4 (L q : ℝ) (e : ℕ → Vec1 d) (ε : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, (‖e (i+1)‖ + Real.sqrt (2*L*ε (i+1))) / (Real.sqrt q)^(i+1)

noncomputable def B4 (q : ℝ) (ε : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, ε (i+1) / q^(i+1)

def claim_1 : Prop :=
  ∀ (d : ℕ) (S : Set (Vec1 d)) (g h : Vec1 d → ℝ) (G : Vec1 d → Vec1 d)
    (L μ : ℝ) (xopt : Vec1 d) (u e : ℕ → Vec1 d) (ε : ℕ → ℝ),
    0 < L → 0 < μ → μ < L →
    ConvexOn ℝ Set.univ g → (∀ x, HasGradientAt g (G x) x) →
    (∀ x y, ‖G x - G y‖ ≤ L * ‖x-y‖) →
    (∀ x z, g x + ⟪G x, z-x⟫ + μ/2 * ‖z-x‖^2 ≤ g z) →
    S.Nonempty → ConvexOn ℝ S h → (∀ b : ℝ, IsClosed {x | x ∈ S ∧ h x ≤ b}) →
    xopt ∈ S → (∀ z ∈ S, g xopt + h xopt ≤ g z + h z) →
    let a := Real.sqrt (μ/L)
    let q := 1-a
    (∀ i, step1 S h G L (look4 u a i) (u (i+1)) (e (i+1)) (ε (i+1))) →
    ∀ k : ℕ, 1 ≤ k → u k ∈ S ∧
      (u 0 ∈ S → g (u k) + h (u k) - (g xopt + h xopt) ≤
        q^k * (Real.sqrt (2*(g (u 0) + h (u 0) - (g xopt + h xopt))) +
          A4 L q e ε k * Real.sqrt (2/μ) + Real.sqrt (B4 q ε k))^2)

end Audit.A11188s3
