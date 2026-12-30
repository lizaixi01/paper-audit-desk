import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11172s1

open Matrix Filter Topology

abbrev Vec1 (n : ℕ) := Fin n → ℝ
abbrev Mat1 (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

def eigen1 (Q : Mat1 n) : Set ℝ :=
  {a | ∃ v : Vec1 n, v ≠ 0 ∧ Q *ᵥ v = a • v}

noncomputable def obj1 (Q : Mat1 n) (q : Vec1 n) (d : ℝ) (v : Vec1 n) :=
  v ⬝ᵥ (Q *ᵥ v) / 2 + q ⬝ᵥ v + d / 2 * (v ⬝ᵥ v)

def step1 (Q : Mat1 n) (q : Vec1 n) (d r : ℝ) (x z u : ℕ → Vec1 n) : Prop :=
  ∀ k : ℕ, Q *ᵥ x (k+1) + r • x (k+1) = r • z k - u k - q ∧
    (d+r) • z (k+1) = u k + r • x (k+1) ∧
    u (k+1) = u k + r • (x (k+1) - z (k+1))

noncomputable def fac1 (d r a : ℝ) := (r^2 + a*d) / (r^2 + a*d + (a+d)*r)

def worst1 (Q : Mat1 n) (d r f : ℝ) : Prop :=
  IsGreatest (fac1 d r '' eigen1 Q) f

noncomputable def rho1 (d l h : ℝ) : ℝ :=
  if d < l then Real.sqrt (d*l) else if h < d then Real.sqrt (d*h) else d

noncomputable def val1 (d l h : ℝ) : ℝ :=
  if d < l then (1 + (d+l)/(2*Real.sqrt (d*l)))⁻¹ else
  if h < d then (1 + (d+h)/(2*Real.sqrt (d*h)))⁻¹ else 1/2

noncomputable def err1 (v : Vec1 n) : ℝ := Real.sqrt (v ⬝ᵥ v)

def claim_1 : Prop :=
  ∀ (n : ℕ) (Q : Mat1 n) (q : Vec1 n) (d l h : ℝ), 0 < n → Q.PosDef → 0 < d →
    IsLeast (eigen1 Q) l → IsGreatest (eigen1 Q) h →
    (∀ r : ℝ, 0 < r → ∃ f : ℝ, f ∈ Set.Ioo 0 1 ∧ worst1 Q d r f ∧
      ∀ x z u, step1 Q q d r x z u →
        ∃ v : Vec1 n, (∀ y, obj1 Q q d v ≤ obj1 Q q d y) ∧
          Tendsto x atTop (𝓝 v) ∧ Tendsto z atTop (𝓝 v) ∧
          ∀ k : ℕ, z k ≠ v → err1 (z (k+1) - v) ≤ f * err1 (z k - v)) ∧
    (0 < rho1 d l h ∧ worst1 Q d (rho1 d l h) (val1 d l h) ∧
      ∀ r : ℝ, 0 < r → ∀ f, worst1 Q d r f → val1 d l h ≤ f)

end Audit.A11172s1
