import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s11

def claim_1 : Prop :=
  ∀ (F E : Type*) [Field F] [Field E] [Fintype F] [Fintype E] [Algebra F E]
    (φ ψ : E →ₗ[F] E) (g h : E → E),
    (∀ x : E, ∃ a : F, a ≠ 0 ∧ (algebraMap F E) a = h (ψ x)) →
    (Function.Bijective (fun x : E => h (ψ x) • φ x + g (ψ x))) ↔
    ((∀ x : E, φ x = 0 → ψ x = 0 → x = 0) ∧
     (Set.BijOn (fun x : E => h x * φ x + ψ (g x)) (Set.range ψ) (Set.range ψ)))

end Audit.A3475s11
