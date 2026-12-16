import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4402s11

abbrev Triple := ℝ × ℝ × ℝ

def ConeInterior (v : Triple) : Prop :=
  0 < v.1 + v.2.1 + v.2.2 ∧
  0 < v.1*v.2.1 + v.1*v.2.2 + v.2.1*v.2.2

noncomputable def meetNum (u v : Triple) : ℝ :=
  u.1 * (v.2.1 + v.2.2) + u.2.1 * (v.1 + v.2.2) + u.2.2 * (v.1 + v.2.1)

noncomputable def curveClass : Triple := (1,1,1)

noncomputable def restrictionClass (s r : ℝ) : Triple := (9-9*r, 3-9*s, 0)

noncomputable def gEdge (s r t : ℝ) : ℝ :=
  meetNum curveClass (restrictionClass s r) - t * meetNum curveClass curveClass

noncomputable def fEdge (s r : ℝ) : ℝ :=
  sSup (insert 0 {t : ℝ | 0 < t ∧
    ConeInterior (restrictionClass s r - t • curveClass)})

def restrictedBody (s : ℝ) : Set Triple :=
  {v | v.1 ∈ Set.Icc (0:ℝ) 1 ∧ v.2.1 ∈ Set.Icc 0 (fEdge s v.1) ∧
    v.2.2 ∈ Set.Icc 0 (gEdge s v.1 v.2.1)}

def fullBody : Set (ℝ × Triple) :=
  closure {v | v.1 ∈ Set.Ico (0:ℝ) (1/3) ∧ v.2 ∈ restrictedBody v.1}

def PolyhedralBody {V : Type} [AddCommGroup V] [Module ℝ V] (A : Set V) : Prop :=
  ∃ B : Set V, B.Finite ∧ A = convexHull ℝ B

def claim_1 : Prop :=
  restrictedBody 0 =
    {p | p.1 ∈ Set.Icc (0:ℝ) 1 ∧
      p.2.1 ∈ Set.Icc 0 (4-3*p.1-Real.sqrt (9*p.1^2-15*p.1+7)) ∧
      p.2.2 ∈ Set.Icc 0 (24-18*p.1-6*p.2.1)} ∧
  ¬ PolyhedralBody (restrictedBody 0) ∧ ¬ PolyhedralBody fullBody

end Audit.A4402s11
