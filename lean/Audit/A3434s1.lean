import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3434s1

noncomputable def policy (X Y : Type) [Fintype X] [Fintype Y] := X → Y → ℝ

noncomputable def IsPolicy {X Y : Type} [Fintype X] [Fintype Y]
    (p : policy X Y) : Prop :=
  ∀ x, (∀ y, 0 ≤ p x y) ∧ ∑ y, p x y = 1

noncomputable def IsDistribution {X : Type} [Fintype X]
    (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

noncomputable def sigmoid (t : ℝ) : ℝ := 1 / (1 + Real.exp (-t))

noncomputable def psi (q : ℝ) : ℝ := Real.log (q / (1 - q))

noncomputable def kl {Y : Type} [Fintype Y] (pi ref : Y → ℝ) : ℝ :=
  ∑ y, pi y * Real.log (pi y / ref y)

noncomputable def preferenceObjective {X Y : Type} [Fintype X] [Fintype Y]
    (rho : X → ℝ) (mu pref : policy X Y) (pstar : X → Y → Y → ℝ)
    (tau : ℝ) (pi : policy X Y) : ℝ :=
  (∑ x, rho x *
    (∑ y, pi x y *
      (∑ y', mu x y' * psi (pstar x y y')))) -
  tau * (∑ x, rho x * kl (pi x) (pref x))

noncomputable def rlhfObjective {X Y : Type} [Fintype X] [Fintype Y]
    (rho : X → ℝ) (pref : policy X Y) (reward : X → Y → ℝ)
    (tau : ℝ) (pi : policy X Y) : ℝ :=
  (∑ x, rho x * (∑ y, pi x y * reward x y)) -
  tau * (∑ x, rho x * kl (pi x) (pref x))

noncomputable def negativeDpoObjective {X Y : Type} [Fintype X] [Fintype Y]
    (rho : X → ℝ) (mu pref : policy X Y)
    (pstar : X → Y → Y → ℝ) (tau : ℝ) (pi : policy X Y) : ℝ :=
  ∑ x, rho x *
    (∑ y, mu x y *
      (∑ y', mu x y' *
        pstar x y y' *
          Real.log (sigmoid
            (tau * Real.log (pi x y / pi x y') -
             tau * Real.log (pref x y / pref x y')))))

noncomputable def IsOptimal {X Y : Type} [Fintype X] [Fintype Y]
    (objective : policy X Y → ℝ) (pi : policy X Y) : Prop :=
  IsPolicy pi ∧ ∀ other, IsPolicy other → objective pi ≥ objective other

noncomputable def claim_1 : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y]
    (rho : X → ℝ) (mu pref : policy X Y)
    (pstar : X → Y → Y → ℝ) (tau : ℝ),
    IsDistribution rho ∧
    IsPolicy mu ∧ IsPolicy pref ∧ 0 < tau ∧
    (∃ reward : X → Y → ℝ, ∀ x y y',
      pstar x y y' = sigmoid (reward x y - reward x y')) →
    ∃ reward : X → Y → ℝ,
      (∀ x y y', pstar x y y' = sigmoid (reward x y - reward x y')) ∧
      {pi | IsOptimal (preferenceObjective rho mu pref pstar tau) pi} =
        {pi | IsOptimal (rlhfObjective rho pref reward tau) pi} ∧
      {pi | IsOptimal (preferenceObjective rho mu pref pstar tau) pi} =
        {pi | IsOptimal (negativeDpoObjective rho mu pref pstar tau) pi}

end Audit.A3434s1
