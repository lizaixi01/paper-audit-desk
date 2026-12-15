import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s13

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def laplacian (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℤ :=
  fun i j =>
    if i = j then (G.degree i : ℤ)
    else if G.Adj i j then -1 else 0

def graphDegree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  G.degree v

def rationalLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (laplacian G).map (Int.castRingHom ℚ)

def generalizedInverseCondition
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : V)
    (L : Matrix V V ℚ) : Prop :=
  rationalLaplacian G * L =
    1 - (fun i _ => if i = q then 1 else 0)

def stepOne (G : SimpleGraph V) [DecidableRel G.Adj] (q : V)
    (D : V → ℤ) (L : Matrix V V ℚ) : V → ℤ :=
  fun v => D v - ∑ w, laplacian G v w *
    ⌊∑ u, L w u * (D u : ℚ)⌋

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    ∀ (q : V) (D : V → ℤ) (L : Matrix V V ℚ),
      generalizedInverseCondition G q L →
      ∀ (E : V → ℤ), E = stepOne G q D L →
        ∀ v, v ≠ q → |E v| < (graphDegree G v : ℤ)

end Audit.A3560s13
