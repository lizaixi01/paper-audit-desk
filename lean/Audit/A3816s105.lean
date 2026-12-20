import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s105

open scoped BigOperators

def eigen {F : Type} [Field F] (p : ℕ) {n : ℕ}
    (A : Fin n → Fin n → Fin n → F) (lam : F) (x : Fin n → F) : Prop :=
  x≠0 ∧ ∀ k, (∑ i, ∑ j, A i j k*x i*x j)=lam*(x k)^p
def claim_1 : Prop :=
  (∀ (F : Type) [Field F] (n : ℕ) (A : Fin n → Fin n → Fin n → F)
    (lam t : F) (x : Fin n → F), t≠0 →
    (eigen 2 A lam (fun i => t*x i) ↔ eigen 2 A lam x)) ∧
  (∃ n : ℕ, ∃ (A : Fin n → Fin n → Fin n → ℝ) (lam t : ℝ) (x : Fin n → ℝ),
    t≠0 ∧ eigen 1 A lam x ∧ ¬eigen 1 A lam (fun i => t*x i))

end Audit.A3816s105
