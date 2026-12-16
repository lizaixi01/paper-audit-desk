import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3924s1

/-- The plane $\B = \{(x,y,z) \in \mathbb{R}^3 : x+y+z = 0\}$, as a subtype. -/
def B : Type := {p : ℝ × ℝ × ℝ // p.1 + p.2.1 + p.2.2 = 0}

/-- The six coordinate directions in $\B$, in cyclic order, so that
consecutive edges meet at $120°$; edges $0$ and $3$ are the two vertical
edges ($0$ the left one, $3$ the right one). -/
def coordinateDirection : Fin 6 → (ℝ × ℝ × ℝ)
  | 0 => (0, -1, 1)
  | 1 => (1, 0, -1)
  | 2 => (-1, 1, 0)
  | 3 => (0, 1, -1)
  | 4 => (-1, 0, 1)
  | 5 => (1, -1, 0)

/-- A hexagon $\eta$ in $\B$ with $120°$ angles and two vertical edges,
given by the nonnegative lengths $l_i$ of its edges in cyclic order
starting from the left vertical edge; the edge vectors must close up. -/
def IsHexagon (l : Fin 6 → ℝ) : Prop :=
  (∀ i, 0 ≤ l i) ∧ ∑ i : Fin 6, l i • coordinateDirection i = (0, 0, 0)

/-- The torsion of a hexagon: the length of its left edge minus that of
its right edge, i.e. of the two edges parallel to the vertical direction.
The parameter $k \in \{0,1,2\}$ selects which of the three coordinate
directions plays the role of the vertical one; $k = 0$ is the torsion of
$\eta$ itself, and $k = 1, 2$ correspond to the two $120°$ rotations
of $\eta$. -/
def torsion (l : Fin 6 → ℝ) : Fin 3 → ℝ
  | 0 => l 0 - l 3
  | 1 => l 1 - l 4
  | 2 => l 2 - l 5

def claim_1 : Prop :=
  ∀ l : Fin 6 → ℝ, IsHexagon l →
    torsion l 0 = torsion l 1 ∧ torsion l 1 = torsion l 2

end Audit.A3924s1
