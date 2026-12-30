import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11188s2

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

noncomputable def look2 (u : ℕ → Vec1 d) (k : ℕ) : Vec1 d :=
  if k = 0 then u 0
  else u k + (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (u k - u (k-1))

noncomputable def A2 (L : ℝ) (e : ℕ → Vec1 d) (ε : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, ((i:ℝ)+1) * (‖e (i+1)‖ / L + Real.sqrt (2 * ε (i+1) / L))

noncomputable def B2 (L : ℝ) (ε : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, ((i:ℝ)+1)^2 * ε (i+1) / L

def claim_1 : Prop :=
  ∀ (d : ℕ) (S : Set (Vec1 d)) (g h : Vec1 d → ℝ) (G : Vec1 d → Vec1 d)
    (L : ℝ) (xopt : Vec1 d) (u e : ℕ → Vec1 d) (ε : ℕ → ℝ),
    0 < L → ConvexOn ℝ Set.univ g → (∀ x, HasGradientAt g (G x) x) →
    (∀ x y, ‖G x - G y‖ ≤ L * ‖x-y‖) →
    S.Nonempty → ConvexOn ℝ S h → (∀ a : ℝ, IsClosed {x | x ∈ S ∧ h x ≤ a}) →
    xopt ∈ S → (∀ z ∈ S, g xopt + h xopt ≤ g z + h z) →
    (∀ i, step1 S h G L (look2 u i) (u (i+1)) (e (i+1)) (ε (i+1))) →
    ∀ k : ℕ, 1 ≤ k → u k ∈ S ∧
      g (u k) + h (u k) - (g xopt + h xopt) ≤
        (2*L) / ((k:ℝ)+1)^2 * (‖u 0 - xopt‖ + 2 * A2 L e ε k + Real.sqrt (2 * B2 L ε k))^2

end Audit.A11188s2
