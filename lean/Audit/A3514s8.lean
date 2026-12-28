import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s8

noncomputable def paperBernoulli (p : ℝ) : MeasureTheory.Measure Bool :=
  ENNReal.ofReal p • MeasureTheory.Measure.dirac (true : Bool) +
    ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac (false : Bool)

noncomputable def paperErdosRenyi (m : ℕ) (p : ℝ) :
    MeasureTheory.Measure (({e : Fin m × Fin m // e.1 < e.2}) → Bool) :=
  MeasureTheory.Measure.pi
    (fun _ : {e : Fin m × Fin m // e.1 < e.2} => paperBernoulli p)

def paperEdgePresent (m : ℕ)
    (f : ({e : Fin m × Fin m // e.1 < e.2}) → Bool)
    (u v : Fin m) : Bool :=
  if h : u < v then f ⟨(u, v), h⟩
  else if h' : v < u then f ⟨(v, u), h'⟩
  else false

def paperTriangle (m : ℕ)
    (f : ({e : Fin m × Fin m // e.1 < e.2}) → Bool)
    (t : Finset (Fin m)) : Prop :=
  t.card = 3 ∧
    ∀ u ∈ t, ∀ v ∈ t, u ≠ v → paperEdgePresent m f u v = true

def paperHasDisjointTriangles (m : ℕ)
    (f : ({e : Fin m × Fin m // e.1 < e.2}) → Bool)
    (k : ℝ) : Prop :=
  ∃ S : Finset (Finset (Fin m)),
    (∀ t ∈ S, paperTriangle m f t) ∧
    (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → t ∩ t' = ∅) ∧
    k ≤ (S.card : ℝ)

def paperEventSet (m : ℕ) (p : ℝ) :
    Set (({e : Fin m × Fin m // e.1 < e.2}) → Bool) :=
  {f | paperHasDisjointTriangles m f
      (2 * (Nat.choose m 3 : ℝ) * p ^ 3)}

def claim_1 : Prop :=
  ∀ p : ℕ → ℝ,
    (∀ᶠ (m : ℕ) in Filter.atTop,
      (1 : ℝ) / (m : ℝ) < p m) →
    Asymptotics.IsLittleO Filter.atTop p
      (fun m : ℕ => (m : ℝ) ^ (-(5 : ℝ) / 6)) →
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ (m : ℕ) in Filter.atTop,
        Real.exp (-C * ((m : ℝ) ^ 3 * (p m) ^ 3)) <
          ENNReal.toReal
            ((paperErdosRenyi m (p m)) (paperEventSet m (p m)))

end Audit.A3514s8
