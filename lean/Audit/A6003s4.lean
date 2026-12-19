import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6003s4

def leftBraceProduct {B : Type} [AddCommGroup B] (dot : B → B → B) : Prop :=
  (∀ x y z, dot x (y + z) + x = dot x y + dot x z) ∧
  (∀ x, dot x 0 = x) ∧ (∀ x, dot 0 x = x) ∧
  (∀ x y z, dot (dot x y) z = dot x (dot y z)) ∧
  ∀ x, ∃ y, dot x y = 0

def dotPower {B : Type} [Zero B] (dot : B → B → B) (x : B) (n : ℕ) : B :=
  Nat.rec 0 (fun _ y => dot x y) n

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ p m : ℕ, p.Prime → m + 1 ≤ p →
    ∀ (B : Type) [AddCommGroup B] [Finite B] (dot : B → B → B),
      Nonempty (B ≃+ (Fin m → ZMod p)) → leftBraceProduct dot →
      ∀ x : B, IsLeast {n : ℕ | 0 < n ∧ dotPower dot x n = 0} p ∧ addOrderOf x = p

end Audit.A6003s4
