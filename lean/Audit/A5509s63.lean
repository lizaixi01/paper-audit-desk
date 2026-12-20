import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Semicontinuity.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5509s63

noncomputable def support0 (u : ℝ → ℝ) : Set ℝ := closure {x | 0 < u x}

noncomputable def fuzzyNumber (u : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
  (∃ x, u x = 1) ∧
  (∀ x y t : ℝ, 0 ≤ t → t ≤ 1 → min (u x) (u y) ≤ u (t*x + (1-t)*y)) ∧
  UpperSemicontinuous u ∧ IsCompact (support0 u)

noncomputable def coreStart (u : ℝ → ℝ) : ℝ := sInf {x | u x = 1}

noncomputable def leftPart (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < sInf (support0 u) then 0 else if x ≤ coreStart u then u x else 1

noncomputable def rightPart (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < coreStart u then 1 else if x ≤ sSup (support0 u) then u x else 0

noncomputable def godelImp (a b : ℝ) : ℝ := if a ≤ b then 1 else b
noncomputable def productImp (a b : ℝ) : ℝ := if a ≤ b then 1 else b / a

noncomputable def comparison (imp : ℝ → ℝ → ℝ) (u v : ℝ → ℝ) : ℝ :=
  ⨅ x : ℝ, min (imp (leftPart v x) (leftPart u x))
    (imp (rightPart u x) (rightPart v x))


def claim_1 : Prop :=
  ∀ u v : ℝ → ℝ, fuzzyNumber u → fuzzyNumber v →
    support0 u ≠ support0 v →
    comparison godelImp u v = 0 ∧ comparison productImp u v = 0

end Audit.A5509s63
