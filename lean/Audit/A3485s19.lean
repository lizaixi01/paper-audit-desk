import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s19

structure DirChar (n : ℕ) where
  toFun : ℤ → ℂ
  periodic : ∀ a : ℤ, toFun (a + (n : ℤ)) = toFun a
  multiplicative : ∀ a b : ℤ, toFun (a * b) = toFun a * toFun b
  vanish_of_not_coprime : ∀ a : ℤ, ¬ Nat.Coprime a.natAbs n → toFun a = 0

structure PrimitiveChar (d : ℕ) where
  toFun : ℤ → ℂ
  periodic : ∀ a : ℤ, toFun (a + (d : ℤ)) = toFun a
  multiplicative : ∀ a b : ℤ, toFun (a * b) = toFun a * toFun b
  vanish_of_not_coprime : ∀ a : ℤ, ¬ Nat.Coprime a.natAbs d → toFun a = 0
  primitive : ∀ e : ℕ, e ∣ d → e < d → ∃ a : ℤ, toFun (a + (e : ℤ)) ≠ toFun a

def charSum (f : ℤ → ℂ) (n e : ℕ) (s : ℤ) : ℂ :=
  ∑ a ∈ Finset.filter (fun a : ℕ => (a : ℤ) ≡ s [ZMOD (e : ℤ)]) (Finset.Icc 1 n), f (a : ℤ)

def coprimeCharSum (f : ℤ → ℂ) (n e : ℕ) (s : ℤ) : ℂ :=
  ∑ a ∈ Finset.filter (fun a : ℕ => Nat.Coprime a n ∧ (a : ℤ) ≡ s [ZMOD (e : ℤ)]) (Finset.Icc 1 n), f (a : ℤ)

def groupedCharSum (f : ℤ → ℂ) (n d e : ℕ) (s : ℤ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 d, f (r : ℤ) *
    ∑ a ∈ Finset.filter (fun a : ℕ => Nat.Coprime a n ∧ (a : ℤ) ≡ (r : ℤ) [ZMOD (d : ℤ)] ∧ (a : ℤ) ≡ s [ZMOD (e : ℤ)]) (Finset.Icc 1 n), (1 : ℂ)

def claim_1 : Prop :=
  ∀ (n d e : ℕ) (s : ℤ) (χ : DirChar n) (χs : PrimitiveChar d),
    0 < n → 0 < d → d ∣ n → e ∣ n →
    (∀ a : ℕ, Nat.Coprime a n → χ.toFun (a : ℤ) = χs.toFun (a : ℤ)) →
    (∀ a : ℕ, ¬ Nat.Coprime a n → χ.toFun (a : ℤ) = 0) →
    charSum χ.toFun n e s = coprimeCharSum χs.toFun n e s ∧
    coprimeCharSum χs.toFun n e s = groupedCharSum χs.toFun n d e s ∧
    (Nat.Coprime s.natAbs e → d ∣ e →
      charSum χ.toFun n e s =
        (∑ r ∈ Finset.filter (fun r : ℕ => Nat.Coprime r d ∧ ((Nat.gcd d e : ℤ) ∣ ((r : ℤ) - s))) (Finset.Icc 1 d), χs.toFun (r : ℤ)) *
          ((Nat.totient n : ℂ) / (Nat.totient (d * e) : ℂ) * (Nat.gcd d e : ℂ)) ∧
      charSum χ.toFun n e s =
        ((Nat.totient n : ℂ) / (Nat.totient (d * e) : ℂ) * (Nat.gcd d e : ℂ)) *
          ∑ r ∈ Finset.filter (fun r : ℕ => Nat.Coprime r d ∧ (r : ℤ) ≡ s [ZMOD ((Nat.gcd d e : ℤ))]) (Finset.Icc 1 d), χs.toFun (r : ℤ) ∧
      charSum χ.toFun n e s =
        ((Nat.totient n : ℂ) / (Nat.totient (d * e) : ℂ) * (Nat.gcd d e : ℂ)) * χs.toFun s ∧
      charSum χ.toFun n e s =
        ((Nat.totient n : ℂ) / (Nat.totient (d * e) : ℂ) * (d : ℂ)) * χs.toFun s ∧
      charSum χ.toFun n e s =
        ((Nat.totient n : ℂ) / (Nat.totient e : ℂ)) * χs.toFun s) ∧
    (¬ d ∣ e → charSum χ.toFun n e s = 0)

end Audit.A3485s19
