import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s14

def claim_1 : Prop :=
  ∀ (A : Type) (Complexes Modules : Type → Prop) (σ : Type)
    (Dle0 Orth : Type → Prop) (H0 : Type → Type)
    (HomSurj : Type → Prop) (IsCoproduct : Type → Type → Type → Prop),
    Complexes σ →
    (∀ X : Type, Dle0 X → (Orth X ↔ HomSurj (H0 X))) ∧
    (∀ M : Type, HomSurj M ↔ Orth M ∧ Modules M)

end Audit.A2919s14
