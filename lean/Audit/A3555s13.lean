import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s13

noncomputable def RaySet (q sigma : ℂ) : Set ℂ :=
  {x : ℂ | ∃ t : ℝ, 0 ≤ t ∧ x = q + t • sigma}

noncomputable def ConeSet (q sigma tau : ℂ) : Set ℂ :=
  {x : ℂ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = q + a • sigma + b • tau}

noncomputable def ReflexConeSet (q sigma tau : ℂ) : Set ℂ :=
  {x : ℂ | x = q ∨ (∃ t : ℝ, 0 ≤ t ∧ x = q + t • sigma) ∨
    (∃ t : ℝ, 0 ≤ t ∧ x = q + t • tau) ∨
    ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x = q + a • sigma + b • tau}

noncomputable def ExposedRay (P : Finset ℂ) (q sigma : ℂ) : Prop :=
  (Nat.card {e : Finset ℂ // e ⊆ P ∧ e.card = 2 ∧
    ((convexHull ℝ (e : Set ℂ)) ∩ RaySet q sigma).Nonempty} : ℝ) <
    (P.card : ℝ) ^ 2 / 9

noncomputable def PointsInSet (P : Finset ℂ) (A : Set ℂ) : ℝ :=
  (Nat.card {p : ℂ // p ∈ P ∧ p ∈ A} : ℝ)

noncomputable def ISet (P : Finset ℂ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | ExposedRay P p.1 p.2 ∨
    ∃ sigma tau : ℂ, ExposedRay P p.1 sigma ∧ ExposedRay P p.1 tau ∧
      ((p.2 ∈ ConeSet p.1 sigma tau ∧
        PointsInSet P (ConeSet p.1 sigma tau) < (P.card : ℝ) / 3) ∨
       (p.2 ∈ ReflexConeSet p.1 sigma tau ∧
        PointsInSet P (ReflexConeSet p.1 sigma tau) < (P.card : ℝ) / 3))}

noncomputable def CircleSubinterval (R : ℝ) (s : Set ℂ) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ b - a < 2 * Real.pi ∧
    s = (fun theta : ℝ => (R : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)) '' Set.Icc a b

noncomputable def claim_1 : Prop :=
  ∀ (P : Finset ℂ) (R : ℝ), 0 < R →
    (∀ p : ℂ, p ∈ P → p ∈ Metric.closedBall (0 : ℂ) R) →
    IsOpen {p : ↥(Metric.closedBall (0 : ℂ) R) × ↥(Metric.sphere (0 : ℂ) R) |
      ((p.1 : ℂ), (p.2 : ℂ)) ∈ ISet P} ∧
    (∀ rho : ℂ, rho ∈ Metric.sphere (0 : ℂ) R → (rho, rho) ∈ ISet P) ∧
    (∀ q : ℂ, q ∈ Metric.closedBall (0 : ℂ) R →
      ({rho : ℂ | rho ∈ Metric.sphere (0 : ℂ) R ∧ (q, rho) ∈ ISet P}).Nonempty ∧
      {rho : ℂ | rho ∈ Metric.sphere (0 : ℂ) R ∧ (q, rho) ∈ ISet P} ≠
        Metric.sphere (0 : ℂ) R ∧
      CircleSubinterval R
        {rho : ℂ | rho ∈ Metric.sphere (0 : ℂ) R ∧ (q, rho) ∈ ISet P})

end Audit.A3555s13
