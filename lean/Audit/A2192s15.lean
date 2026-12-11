import Mathlib

set_option autoImplicit false

namespace Audit.A2192s15

def pathDegree (n : ℕ) (i : Fin n) : ℝ :=
  if n ≤ 1 then 0
  else if i.val = 0 ∨ i.val = n - 1 then 1
  else 2

def pathAdj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j.val = i.val + 1 ∨ i.val = j.val + 1 then 1 else 0

def pathDeg (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (pathDegree n)

def aAlphaPath (α : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  α • pathDeg n + (1 - α) • pathAdj n

noncomputable def rhoAAlphaPath (α : ℝ) (n : ℕ) : ℝ :=
  sSup ((fun z : ℂ => ‖z‖) '' ↑(Polynomial.roots (Matrix.charpoly (Matrix.map (aAlphaPath α n) fun x : ℝ => (x : ℂ)))).toFinset)

def claim_1 : Prop :=
  ∀ (n : ℕ) (α : ℝ), 0 < n → 0 ≤ α → α ≤ 1 →
    ((0 ≤ α ∧ α ≤ 1 / 2 →
      2 * α + 2 * (1 - α) * Real.cos (Real.pi / (n : ℝ)) ≤ rhoAAlphaPath α n) ∧
    (1 / 2 < α ∧ α ≤ 1 →
      2 * α + 2 * α * Real.cos (Real.pi / (n : ℝ)) - 2 * (2 * α - 1) * Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ rhoAAlphaPath α n) ∧
    ((rhoAAlphaPath α n =
      (if α ≤ 1 / 2 then
        2 * α + 2 * (1 - α) * Real.cos (Real.pi / (n : ℝ))
       else
        2 * α + 2 * α * Real.cos (Real.pi / (n : ℝ)) - 2 * (2 * α - 1) * Real.cos (Real.pi / ((n : ℝ) + 1))))
     ↔ α = 1 / 2))

end Audit.A2192s15
