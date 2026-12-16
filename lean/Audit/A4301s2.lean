import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4301s2

noncomputable def mEdge {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift
    ⟨fun u v => w (min (G.degree u) (G.degree v)) (max (G.degree u) (G.degree v)),
      fun u v => congrArg₂ w (min_comm (G.degree u) (G.degree v)) (max_comm (G.degree u) (G.degree v))⟩ e

noncomputable def mPoly {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : ℝ) : ℝ :=
  mEdge G (fun i j => x ^ i * y ^ j)

noncomputable def eulerX (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  x * deriv (fun t => F t y) x

noncomputable def eulerY (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  y * deriv (F x) y

noncomputable def mellinX (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, F t y / t

noncomputable def mellinY (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, F x t / t

noncomputable def signedOp (d s : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (n : ℤ) :=
  if 0 ≤ n then d^[n.toNat] else s^[(-n).toNat]

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (terms : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℝ),
    mEdge G (fun i j => ∑ z ∈ terms, a z * (i : ℝ) ^ z.1 * (j : ℝ) ^ z.2) =
    ∑ z ∈ terms, a z * (signedOp eulerX mellinX z.1
      (signedOp eulerY mellinY z.2 (mPoly G)) 1 1)

end Audit.A4301s2
