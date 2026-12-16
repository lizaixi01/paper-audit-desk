import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3680s32

def claim_1 : Prop :=
  ∀ (k h : ℕ) (q : Type*) [Field q] [Fintype q]
    (c : Fin h → Fin k → q)
    (I : Finset (Fin k)) (J J'' : Finset (Fin h))
    (j₀ : Fin h),
    j₀ ∈ J →
    J'' ⊆ J.erase j₀ →
    J''.card = I.card →
    ∃ μ : Fin h → q,
      (∃ j ∈ J, μ j ≠ 0) ∧
      ∀ i ∈ I,
        c j₀ i = ∑ j ∈ J'', μ j * c j i

end Audit.A3680s32
