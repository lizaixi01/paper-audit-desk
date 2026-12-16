import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4301s3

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

noncomputable def oneS (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, F t / t

noncomputable def shiftDiag (a : ℤ) (F : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  x ^ a * F x x

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r s k : ℕ) (a : ℤ), 1 ≤ k →
    let F := shiftDiag a (eulerX^[r] (eulerY^[s] (mPoly G)))
    (∀ i < k, IntervalIntegrable (fun t => (oneS^[i] F) t / t)
      MeasureTheory.volume (0 : ℝ) 1) ∧
    mEdge G (fun i j => (i : ℝ) ^ r * (j : ℝ) ^ s / ((i : ℝ) + j + a) ^ k) =
      (oneS^[k] F) 1

end Audit.A4301s3
