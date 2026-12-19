import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5487s2

open Set
abbrev D := ENNReal
abbrev I := Set.Icc (0 : ℝ) 1
abbrev F := D → I

def distLaw (f : F) :=
  f 0 = 0 ∧ f ⊤ = 1 ∧ Monotone f ∧
  ∀ t ∈ Ioo (0 : D) ⊤, ContinuousWithinAt f (Iic t) t

noncomputable def inverse (f : F) (y : I) : D := sInf {x : D | y < f x}

def claim_1 : Prop := ∀ f : F, distLaw f → ∀ a b : D, a ≤ b →
  (ContinuousOn f (Icc a b) ↔ StrictMonoOn (inverse f) (Icc (f a) (f b))) ∧
  (ContinuousOn f (Ioo a b) ↔ StrictMonoOn (inverse f)
    (Ioo (sInf (f '' Ioi a)) (sSup (f '' Iio b)))) ∧
  (StrictMonoOn f (Icc a b) ↔ ContinuousOn (inverse f) (Icc (f a) (f b)))

end Audit.A5487s2
