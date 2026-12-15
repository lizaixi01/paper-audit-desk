import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s25

def PrimePower (q : Nat) : Prop :=
  ∃ p : Nat, p.Prime ∧ ∃ k : Nat, 1 ≤ k ∧ q = p ^ k

structure NonBinaryCode where
  q : Nat
  n : Nat
  V : Type
  [fintypeV : Fintype V]
  codewords : Finset V
  zero : V
  zero_mem : zero ∈ codewords
  add : V → V → V
  add_mem : ∀ X Y, X ∈ codewords → Y ∈ codewords → add X Y ∈ codewords
  add_zero : ∀ X, add X zero = X
  zero_add : ∀ X, add zero X = X
  add_comm : ∀ X Y, add X Y = add Y X
  add_left_cancel : ∀ X Y Z, add X Y = add X Z → Y = Z
  add_assoc : ∀ X Y Z, add (add X Y) Z = add X (add Y Z)
  self_add : ∀ X, X ∈ codewords → add X X = zero
  distance : V → V → Nat
  translation_invariant : ∀ X Y Z, X ∈ codewords → Y ∈ codewords → Z ∈ codewords →
    distance X Y = distance (add X Z) (add Y Z)
  equidistant : ∀ X Y, X ∈ codewords → Y ∈ codewords → X ≠ Y → distance X Y = 2
  ambient_card : Fintype.card V = q ^ n

def claim_1 : Prop :=
  ∀ q : Nat, PrimePower q → 2 < q →
    ∃ n : Nat, ∃ C : NonBinaryCode,
      C.q = q ∧ C.n = n ∧ C.codewords.card > 2 ^ n

end Audit.A3914s25
