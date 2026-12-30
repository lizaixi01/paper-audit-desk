import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2678s25

def isStable {m : ℕ} (p : MvPolynomial (Fin m) ℂ) : Prop :=
  ∀ z : Fin m → ℂ, (∀ j : Fin m, 0 < (z j).im) → MvPolynomial.eval z p ≠ 0

def isRealStable {m : ℕ} (p : MvPolynomial (Fin m) ℝ) : Prop :=
  isStable (MvPolynomial.map (algebraMap ℝ ℂ) p)

def above {m : ℕ} (p : MvPolynomial (Fin m) ℝ) : Set (Fin m → ℝ) :=
  {z : Fin m → ℝ | ∀ t : Fin m → ℝ, (∀ j : Fin m, 0 ≤ t j) → 0 < MvPolynomial.eval (z + t) p}

noncomputable def barrier {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (i : Fin m) (z : Fin m → ℝ) : ℝ :=
  MvPolynomial.eval z (MvPolynomial.pderiv i p) / MvPolynomial.eval z p

def claim_1 : Prop :=
  ∀ (m : ℕ) (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) (i : Fin m),
    isRealStable p → z ∈ above p → barrier p i z < 1 → z ∈ above (p - MvPolynomial.pderiv i p)

end Audit.A2678s25
