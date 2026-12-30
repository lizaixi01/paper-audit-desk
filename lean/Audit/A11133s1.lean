import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Pi

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11133s1

abbrev Vec3 := Fin 3 → ℝ

noncomputable def inner3 (a b : Vec3) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

noncomputable def euclid (u : Vec3) : ℝ :=
  Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)

def validVector (u : Vec3) : Prop :=
  (∀ i, ∃ z : ℤ, u i = (z : ℝ)) ∧
  euclid u = u 0 + u 1 + u 2 ∧
  ∃ r : ℕ, 0 < r ∧ euclid u = (r : ℝ)^2

def fTriple (u v w : Vec3) : Prop :=
  validVector u ∧ validVector v ∧ validVector w ∧
  2 * inner3 u v - inner3 v w - inner3 w u =
    2 * euclid u * euclid v - euclid v * euclid w - euclid w * euclid u ∧
  2 * inner3 u w - inner3 v w - inner3 v u =
    2 * euclid u * euclid w - euclid v * euclid w - euclid v * euclid u ∧
  2 * inner3 v w - inner3 v u - inner3 w u =
    2 * euclid v * euclid w - euclid v * euclid u - euclid w * euclid u

noncomputable def newVec (a b c : Vec3) : Vec3 := fun i => 2 * (a i + b i) - c i

def claim_1 : Prop :=
  ∀ u v w : Vec3, fTriple u v w →
    let x := newVec u v w
    let y := newVec w v u
    let z := newVec w u v
    (fTriple u v x ∧ fTriple u w z ∧ fTriple v w y) ∧
    (euclid x ^ 2 = (2 * euclid u + 2 * euclid v - euclid w)^2 ∧
     euclid y ^ 2 = (2 * euclid w + 2 * euclid v - euclid u)^2 ∧
     euclid z ^ 2 = (2 * euclid w + 2 * euclid u - euclid v)^2)

end Audit.A11133s1
