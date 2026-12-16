import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2600s1

open Polynomial

/-- The generator polynomial g_{421}(x) = (x-1)^4 (x-ω)^2 (x-ω^2). -/
noncomputable def g421 (p : ℕ) (ω : ZMod p) : Polynomial (ZMod p) :=
  (X - 1) ^ 4 * (X - C ω) ^ 2 * (X - C (ω ^ 2))

/-- The cyclic code C_{421} in F_p[x]/<x^n - 1> with n = 3p. -/
noncomputable def C421 (p : ℕ) (ω : ZMod p) : Set (Polynomial (ZMod p)) :=
  {c | g421 p ω ∣ c ∧ c.natDegree < 3 * p}

/-- Symbol-pair distance D_p(x,y) between words of length 3p. -/
noncomputable def pairDist (p : ℕ) (x y : Polynomial (ZMod p)) : ℕ :=
  (Finset.univ.filter (fun i : Fin (3 * p) =>
    (x.coeff (i : ℕ), x.coeff (((i : ℕ) + 1) % (3 * p))) ≠
      (y.coeff (i : ℕ), y.coeff (((i : ℕ) + 1) % (3 * p))))).card

/-- Minimum symbol-pair distance d_p of C_{421}. -/
noncomputable def minPairDist (p : ℕ) (ω : ZMod p) : ℕ :=
  sInf {d | ∃ x ∈ C421 p ω, ∃ y ∈ C421 p ω, x ≠ y ∧ d = pairDist p x y}

def claim_1 : Prop :=
  ∀ (p : ℕ) (_hp : p.Prime),
    ∀ ω : ZMod p, ω ^ 3 = 1 ∧ ω ≠ 1 →
      minPairDist p ω = 9 ∧
        Nat.card {c // c ∈ C421 p ω} = p ^ (3 * p - 9 + 2)

end Audit.A2600s1
