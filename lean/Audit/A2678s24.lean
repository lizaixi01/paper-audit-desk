import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2678s24

def isStable {m : ℕ} (p : MvPolynomial (Fin m) ℂ) : Prop :=
  ∀ z : Fin m → ℂ, (∀ i : Fin m, 0 < (z i).im) → MvPolynomial.eval z p ≠ 0

def isRealStable {m : ℕ} (p : MvPolynomial (Fin m) ℝ) : Prop :=
  isStable (MvPolynomial.map (algebraMap ℝ ℂ) p)

def aboveRoots {m : ℕ} (p : MvPolynomial (Fin m) ℝ) : Set (Fin m → ℝ) :=
  {z : Fin m → ℝ | ∀ t : Fin m → ℝ, (∀ i : Fin m, 0 ≤ t i) → 0 < MvPolynomial.eval (z + t) p}

def stdBasis {m : ℕ} (j : Fin m) : Fin m → ℝ :=
  fun k : Fin m => if k = j then 1 else 0

noncomputable def coordDeriv {m : ℕ} (j : Fin m) (f : (Fin m → ℝ) → ℝ) (z : Fin m → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (fun k : Fin m => if k = j then t else z k)) (z j)

noncomputable def barrierPhi {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (i : Fin m) (z : Fin m → ℝ) : ℝ :=
  coordDeriv i (fun w : Fin m → ℝ => MvPolynomial.eval w p) z / MvPolynomial.eval z p

def claim_1 : Prop :=
  ∀ (m : ℕ) (p : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ),
    isRealStable p →
    z ∈ aboveRoots p →
    ∀ (i j : Fin m) (δ : ℝ),
      0 ≤ δ →
      barrierPhi p i (z + δ • stdBasis j) ≤ barrierPhi p i z ∧
      barrierPhi p i (z + δ • stdBasis j) ≤
        barrierPhi p i z + δ * coordDeriv j (barrierPhi p i) (z + δ • stdBasis j)

end Audit.A2678s24
