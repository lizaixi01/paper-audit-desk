import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9264

def runs {α : Type*} [DecidableEq α] : List α → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: l => (if a = b then 0 else 1) + runs (b :: l)

def ins1 {α : Type*} [DecidableEq α] (x y : List α) : Prop :=
  List.Sublist x y ∧ y.length = x.length + 1

def claim_1 : Prop :=
  ∀ q n : ℕ, ∀ x y : List (Fin q), ins1 x y → runs x ≤ runs y

end Audit.A9264
