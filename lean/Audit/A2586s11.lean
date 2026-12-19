import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2586s11

open Matrix Finset

def weighing {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : Prop :=
  (∀ i j, W i j ∈ ({-1,0,1} : Finset ℤ)) ∧ W * W.transpose = (k : ℤ) • 1

def unbiased {n : ℕ} (W V : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : Prop :=
  ∃ m : ℕ, ∃ U : Matrix (Fin n) (Fin n) ℤ,
    k = m*m ∧ weighing U k ∧ W * V.transpose = (m : ℤ) • U

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n k : ℕ) (S : Finset (Matrix (Fin n) (Fin n) ℤ)),
    (∀ W ∈ S, weighing W k) →
    (∀ W ∈ S, ∀ V ∈ S, W ≠ V → unbiased W V k) →
    (S.card : ℚ) ≤ ((n : ℚ)-1)*((n : ℚ)+4)/6 ∧
    (0 < 3*(k : ℚ)-((n : ℚ)+2) →
      (S.card : ℚ) ≤ (k : ℚ)*((n : ℚ)-1)/(3*(k : ℚ)-((n : ℚ)+2)))

end Audit.A2586s11
