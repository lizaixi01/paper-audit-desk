import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s4

def indVec (n : ℕ) (B : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ B then 1 else 0

def schubertBases (n : ℕ) (S : Finset (Fin n)) : Set (Finset (Fin n)) :=
  { T | T.card = S.card ∧ ∀ h : T.card = S.card, ∀ i : Fin S.card, T.orderEmbOfFin h i ≤ S.orderEmbOfFin rfl i }

def schubertPolytope (n : ℕ) (S : Finset (Fin n)) : Set (Fin n → ℝ) :=
  convexHull ℝ ((fun B => indVec n B) '' schubertBases n S)

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ S : Finset (Fin n),
    schubertPolytope n S =
      { x : Fin n → ℝ |
        (∀ i, 0 ≤ x i) ∧ (∑ i, x i = (S.card : ℝ)) ∧
        ∀ j : Fin S.card, ((j.val + 1 : ℕ) : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i => i ≤ S.orderEmbOfFin rfl j), x i }

end Audit.A1640s4
