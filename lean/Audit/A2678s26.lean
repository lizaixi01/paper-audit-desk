import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2678s26

def isStable {m : ℕ} (p : MvPolynomial (Fin m) ℂ) : Prop :=
  ∀ z : Fin m → ℂ, (∀ i : Fin m, 0 < (z i).im) → MvPolynomial.eval z p ≠ 0

def isRealStable {m : ℕ} (p : MvPolynomial (Fin m) ℂ) : Prop :=
  isStable p ∧ ∃ q : MvPolynomial (Fin m) ℝ, p = MvPolynomial.map (algebraMap ℝ ℂ) q

def above {m : ℕ} (p : MvPolynomial (Fin m) ℝ) : Set (Fin m → ℝ) :=
  {z : Fin m → ℝ | ∀ t : Fin m → ℝ, (∀ i : Fin m, 0 ≤ t i) → 0 < MvPolynomial.eval (z + t) p}

def basisVec {m : ℕ} (j : Fin m) : Fin m → ℝ :=
  fun k => if k = j then 1 else 0

noncomputable def barrier {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (i : Fin m) (z : Fin m → ℝ) : ℝ :=
  MvPolynomial.eval z (MvPolynomial.pderiv i p) / MvPolynomial.eval z p

def claim_1 : Prop :=
  ∀ (m : ℕ) (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) (δ : ℝ) (j : Fin m),
    isRealStable (MvPolynomial.map (algebraMap ℝ ℂ) p) →
    z ∈ above p →
    0 < δ →
    barrier p j z ≤ 1 - 1 / δ →
    ∀ i : Fin m,
      barrier (p - MvPolynomial.pderiv j p) i (z + δ • basisVec j) ≤ barrier p i z

end Audit.A2678s26
