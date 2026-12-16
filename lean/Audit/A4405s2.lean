import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4405s2

abbrev Word (n : ℕ) := Fin n → Bool

def adjacent {n : ℕ} (x y : Word n) : Prop :=
  (Finset.univ.filter fun i => x i ≠ y i).card = 1

def perfect {n : ℕ} (V : Finset (Word n)) (p : V → V) : Prop :=
  Function.Involutive p ∧ ∀ x : V, adjacent x.val (p x).val

def claim_1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ V : Finset (Word n),
    (∃! p : V → V, perfect V p) → V.card ≤ 2^(n-1)

end Audit.A4405s2
