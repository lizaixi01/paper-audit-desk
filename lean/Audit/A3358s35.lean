import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s35

open scoped BigOperators

def LastStep (n m : ℕ)
    (muHat muOLS : EuclideanSpace ℝ (Fin n))
    (gammaHat gammaBar C A : ℝ) : Prop :=
  gammaHat = gammaBar ∧
  gammaBar = C / A ∧
  muHat - muOLS = (gammaHat / gammaBar) • (muOLS - muOLS) ∧
  muHat = muOLS

def claim_1 : Prop :=
  (∀ (n m k : ℕ) (hk : k < m)
      (muPrev muHat muOLS : EuclideanSpace ℝ (Fin n))
      (gammaHat gammaBar C A : ℝ),
    gammaBar = C / A →
    0 < gammaBar →
    gammaHat < gammaBar →
    muHat - muPrev = (gammaHat / gammaBar) • (muOLS - muPrev) →
    dist muHat muPrev < dist muOLS muPrev) ∧
  (∀ (n m : ℕ)
      (muHat muOLS : EuclideanSpace ℝ (Fin n))
      (gammaHat gammaBar C A : ℝ),
    gammaHat = gammaBar ∧
    gammaBar = C / A ∧
    muHat - muOLS = (gammaHat / gammaBar) • (muOLS - muOLS) →
    muHat = muOLS)

end Audit.A3358s35
