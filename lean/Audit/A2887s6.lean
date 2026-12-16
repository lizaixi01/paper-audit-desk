import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2887s6

def claim_1 : Prop :=
  ∀ (d : ℕ) (lam : Fin (d + 1) → ℕ)
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a b : V) (p q : V →ₗ[ℂ] V),
    (∀ x y : V, inner ℂ (q x) y = inner ℂ x (q y)) →
    (∀ v : V, q (q v) =
      (∏ i : Fin d, (((i : ℕ) + 1 : ℕ) : ℂ) ^ (lam i.castSucc - lam i.succ)) • q v) →
    inner ℂ (q (p a)) (q (p b)) = inner ℂ (p a) (q (q (p b))) ∧
    inner ℂ (p a) (q (q (p b))) =
      (∏ i : Fin d, (((i : ℕ) + 1 : ℕ) : ℂ) ^ (lam i.castSucc - lam i.succ)) *
        inner ℂ (p a) (q (p b))

end Audit.A2887s6
