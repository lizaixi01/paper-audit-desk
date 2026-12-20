import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s59

open scoped BigOperators

def eigenpair {F : Type} [Field F] {n : ℕ} (A : Fin n → Fin n → Fin n → F)
    (lam : F) (x : Fin n → F) : Prop :=
  x ≠ 0 ∧ ∀ k, (∑ i, ∑ j, A i j k * x i * x j) = lam * x k
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (A : Fin n → Fin n → Fin n → F)
      (lam t : F) (x : Fin n → F), t ≠ 0 → eigenpair A lam x →
    eigenpair A (t*lam) (fun i => t*x i)

end Audit.A3816s59
