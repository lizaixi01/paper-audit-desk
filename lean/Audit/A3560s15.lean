import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s15

open Finset

noncomputable def jFun (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℚ) (q p v : Fin n) : ℚ :=
  (∑ i : Fin n, (((∑ k : Fin n, if k = i then (1 : ℚ) else 0) -
      (if i = q then (1 : ℚ) else 0)) *
    (Matrix.adjugate (fun r c : Fin n =>
        Q r c + (if r = i then (1 : ℚ) else 0) - (if c = i then (1 : ℚ) else 0)) v p)) /
    (Matrix.det (fun r c : Fin n =>
        Q r c + (if r = i then (1 : ℚ) else 0) - (if c = i then (1 : ℚ) else 0))))

def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (Q : Matrix (Fin n) (Fin n) ℚ) (q : Fin n),
    (∀ i j : Fin n, Q i j = Q j i) →
    (∀ i j : Fin n, i ≠ j → Q i j ≤ 0) →
    (∀ i : Fin n, ∑ j : Fin n, Q i j = 0) →
    Matrix.rank Q = (n : ℕ) - 1 →
    (3 * ∑ v : Fin n, ∑ p : Fin n, jFun n Q q p v * Q v v) > 0

end Audit.A3560s15
