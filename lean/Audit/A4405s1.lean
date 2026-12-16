import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4405s1

abbrev Prefix (d : ℕ) := Fin d → Bool

def linked {d : ℕ} (x y : Prefix d) : Prop :=
  (Finset.univ.filter fun i => x i ≠ y i).card ≤ 1

def samePattern {d : ℕ} (M : Matrix (Prefix d) (Prefix d) (ZMod 3)) : Prop :=
  ∀ x y, M x y ≠ 0 ↔ linked x y

def claim_1 : Prop :=
  ∀ d : ℕ, ∃ A B : Matrix (Prefix d) (Prefix d) (ZMod 3),
    A * B = 1 ∧ B * A = 1 ∧ samePattern A ∧ samePattern B

end Audit.A4405s1
