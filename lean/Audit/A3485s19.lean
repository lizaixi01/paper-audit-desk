import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s19

structure PrimitiveCharacter where
  modulus : ℕ
  value : ℤ → ℂ

structure DirichletCharacter where
  modulus : ℕ
  conductor : ℕ
  value : ℤ → ℂ
  primitive : PrimitiveCharacter

def gcdZ (a : ℤ) (n : ℕ) : ℕ :=
  Nat.gcd a.natAbs n

def characterSum (χ : DirichletCharacter) (e : ℕ) (s : ℤ) : ℂ :=
  Finset.sum (Finset.Icc 1 χ.modulus) fun a =>
    if Int.ModEq (a : ℤ) s e then χ.value (a : ℤ) else 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (χ : DirichletCharacter) (d e : ℕ) (s : ℤ),
    0 < n →
    χ.modulus = n →
    χ.conductor = d →
    χ.primitive.modulus = d →
    d ∣ n →
    e ∣ n →
    (∀ a : ℕ,
      χ.value (a : ℤ) =
        if Nat.gcd a n = 1 then χ.primitive.value (a : ℤ) else 0) →
    if d ∣ e ∧ gcdZ s e = 1 then
      characterSum χ e s =
        (Nat.totient n : ℂ) / (Nat.totient e : ℂ) * χ.primitive.value s
    else
      characterSum χ e s = 0

end Audit.A3485s19
