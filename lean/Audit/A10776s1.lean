import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10776s1

-- The two colours of the source determine which activity is used at each vertex.
noncomputable def biHomPartition {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (adj : V → V → Bool) (side : V → Bool) (target : Fin m → Fin m → Bool)
    (μ lam : Fin m → ℝ) : ℝ :=
  ∑ f : V → Fin m,
    if ∀ u v : V, adj u v = true → target (f u) (f v) = true then
      ∏ v : V, if side v = true then μ (f v) else lam (f v)
    else 0

def claim_1 : Prop :=
  ∀ (N d m : ℕ) (G : Fin N → Fin N → Bool) (side : Fin N → Bool)
    (H : Fin m → Fin m → Bool) (μ lam : Fin m → ℝ),
    -- [REPAIR] The real exponent N/(2d) in (10) requires positive degree.
    0 < d →
    (∀ u v, G u v = G v u) →
    (∀ u v, G u v = true → side u ≠ side v) →
    (∀ u, (Finset.univ.filter (fun v => G u v = true)).card = d) →
    (∀ i j, H i j = H j i) →
    -- [REPAIR] The sentence following (10) leaves the two systems implicit.
    -- Use the positive activity domain of (10) separately on the two parts.
    (∀ i, 0 < μ i ∧ 0 < lam i) →
    biHomPartition G side H μ lam ≤
      Real.rpow
        (biHomPartition (V := Bool × Fin d)
          (fun u v => decide (u.1 ≠ v.1)) Prod.fst H μ lam)
        ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A10776s1
