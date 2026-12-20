import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s21

open scoped BigOperators

def triCount {n : ℕ} (ab ac bc : Fin n × Fin n → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
    (fun t => ab (t.1,t.2.1) = true ∧ ac (t.1,t.2.2)=true ∧ bc (t.2.1,t.2.2)=true)).card
def claim_1 : Prop :=
  ∀ (n : ℕ) (p δ : ℝ) (ab ac bc : Fin n × Fin n → Bool),
    (n:ℝ)^3 ≤ (1+δ)*(n:ℝ)^3*p^3 →
    (triCount ab ac bc : ℝ) ≤ (1+δ)*(n:ℝ)^3*p^3

end Audit.A3514s21
