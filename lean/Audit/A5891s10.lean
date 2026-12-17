import Mathlib.LinearAlgebra.Alternating.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5891s10

def claim_1 : Prop :=
  ∀ (F A : Type) [Field F] [CharZero F] [AddCommGroup A] [Module F A]
    (n : ℕ) (f : MultilinearMap (RingHom.id F) (fun _ : Fin n => A) A) (S : Finset (Fin n)),
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x : Fin n → A, f (x ∘ Equiv.swap i j) = -f x) →
    ∀ (x : Fin n → A) (i j : Fin n), i ∈ S → j ∈ S → i ≠ j → x i = x j → f x = 0

end Audit.A5891s10
