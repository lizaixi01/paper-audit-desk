import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5435s6

open MeasureTheory
open scoped Classical ENNReal RealInnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Bisects {n : ℕ} (p : Space n → ℝ) (U : Set (Space n)) : Prop :=
  volume (U ∩ {x | p x < 0}) = volume U / 2 ∧
  volume (U ∩ {x | 0 < p x}) = volume U / 2

def claim_1 : Prop := ∀ n d : ℕ, 1 ≤ n → 1 ≤ d →
  ∀ U : Fin (Nat.choose (n + d) n - 1) → Set (Space n),
  (∀ i, IsOpen (U i) ∧ volume (U i) < ⊤) →
  ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ p.totalDegree ≤ d ∧
    ∀ i, Bisects (fun x => MvPolynomial.eval (fun j => x j) p) (U i)

end Audit.A5435s6
