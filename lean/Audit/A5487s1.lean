import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5487s1

open Set
abbrev D := ENNReal
abbrev I := Set.Icc (0 : ℝ) 1
abbrev F := D → I

def distLaw (f : F) :=
  f 0 = 0 ∧ f ⊤ = 1 ∧ Monotone f ∧
  ∀ t ∈ Ioo (0 : D) ⊤, ContinuousWithinAt f (Iic t) t

noncomputable def inverse (f : F) (y : I) : D := sInf {x : D | y < f x}

noncomputable def lower (f : F) (x : D) := if x = ⊤ then sSup (f '' Iio ⊤) else f x

def claim_1 : Prop :=
  ∀ f : F, distLaw f → ∀ y : I,
    inverse f y = sSup {t : D | f t ≤ y} ∧
    ∀ x : D, (lower f x ≤ y ↔ x ≤ inverse f y)

end Audit.A5487s1
