import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s90

open scoped Topology

noncomputable def corrAbs {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin n))
    (y mu u : EuclideanSpace ℝ (Fin n)) (gamma : ℝ) (j : Fin n) : ℝ :=
  |inner ℝ (x j) (y - mu - gamma • u)|

noncomputable def maxCorr {n : ℕ} (A : Finset (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin n))
    (y mu u : EuclideanSpace ℝ (Fin n)) (gamma : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ j ∈ A, r = corrAbs x y mu u gamma j}

def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Finset (Fin n)) (x : Fin n → EuclideanSpace ℝ (Fin n))
    (y mu u : EuclideanSpace ℝ (Fin n)), A.Nonempty →
    HasDerivAt (maxCorr A x y mu u)
      (-(sInf {r : ℝ | ∃ j ∈ A, r = |inner ℝ (x j) u|})) 0

end Audit.A3358s90
