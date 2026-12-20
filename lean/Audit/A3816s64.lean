import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s64

open scoped BigOperators

def singular {F : Type} [Field F] {l m n : ℕ} (A : Fin l → Fin m → Fin n → F)
    (σ : F) (r : ℕ) : Prop :=
  ∃ (u : Fin l → F) (v : Fin m → F) (w : Fin n → F),
    u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
    (∀ i, (∑ j, ∑ k, A i j k*v j*w k)=σ*(u i)^r) ∧
    (∀ j, (∑ i, ∑ k, A i j k*u i*w k)=σ*(v j)^r) ∧
    (∀ k, (∑ i, ∑ j, A i j k*u i*v j)=σ*(w k)^r)
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (l m n : ℕ) (A : Fin l → Fin m → Fin n → F),
    singular A 0 1 ↔ singular A 0 2

end Audit.A3816s64
