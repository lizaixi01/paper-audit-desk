import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s4

def residueSum (n : ℕ) (f : ℤ → ℂ) (e : ℕ) (s : ℤ) : ℂ :=
  ∑ a ∈ Finset.Icc (1 : ℤ) (n : ℤ), if a % (e : ℤ) = s % (e : ℤ) then f a else 0

def PrimitiveMod (d : ℕ) (χ : ℤ → ℂ) : Prop :=
  ∀ e : ℕ, e ∣ d → e < d → ∀ s : ℤ,
    residueSum d χ e s = 0

def DirichletMod (n : ℕ) (χ : ℤ → ℂ) : Prop :=
  (∀ a b : ℤ, a % (n : ℤ) = b % (n : ℤ) → χ a = χ b) ∧
  (∀ a : ℤ, ¬ Nat.Coprime a.natAbs n → χ a = 0)

def claim_1 : Prop :=
  ∀ (n d e : ℕ) (χ χs : ℤ → ℂ) (s : ℤ),
    DirichletMod n χ →
    d ∣ n →
    0 < d →
    PrimitiveMod d χs →
    (∀ a : ℤ, Nat.Coprime a.natAbs n → χ a = χs a) →
    e ∣ n →
    residueSum n χ e s =
      if d ∣ e ∧ Nat.Coprime s.natAbs e then
        (Nat.totient n : ℂ) / (Nat.totient e : ℂ) * χs s
      else 0

end Audit.A3485s4
