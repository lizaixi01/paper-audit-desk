import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s4

def intGcd (a : ℤ) (n : ℕ) : ℕ :=
  Nat.gcd (Int.natAbs a) n

def isDirichletChar (n : ℕ) (χ : ℤ → ℂ) : Prop :=
  0 < n ∧
  (∀ a : ℤ, χ (a + (n : ℤ)) = χ a) ∧
  (∀ a : ℤ, 1 < intGcd a n → χ a = 0) ∧
  (∀ a b : ℤ, intGcd a n = 1 → intGcd b n = 1 → χ (a * b) = χ a * χ b) ∧
  (∃ a : ℤ, intGcd a n = 1 ∧ χ a ≠ 0)

def inducesChar (n d : ℕ) (χ ψ : ℤ → ℂ) : Prop :=
  isDirichletChar n χ ∧
  isDirichletChar d ψ ∧
  (∀ a : ℤ, intGcd a n = 1 → χ a = ψ a) ∧
  (∀ a : ℤ, 1 < intGcd a n → χ a = 0)

def isPrimitiveChar (d : ℕ) (ψ : ℤ → ℂ) : Prop :=
  isDirichletChar d ψ ∧
  ∀ e : ℕ, e ∣ d → 0 < e → e < d →
    ¬ ∃ θ : ℤ → ℂ, inducesChar d e ψ θ

def hasConductor (n d : ℕ) (χ : ℤ → ℂ) : Prop :=
  d ∣ n ∧ 0 < d ∧
  (∃ ψ : ℤ → ℂ, inducesChar n d χ ψ ∧ isPrimitiveChar d ψ) ∧
  ∀ e : ℕ, e ∣ n → 0 < e → e < d →
    ¬ ∃ ψ : ℤ → ℂ, inducesChar n e χ ψ

def claim_1 : Prop :=
  ∀ (n d e : ℕ) (s : ℤ) (χ χs : ℤ → ℂ),
    0 < n →
    d ∣ n →
    e ∣ n →
    0 < e →
    hasConductor n d χ →
    inducesChar n d χ χs →
    isPrimitiveChar d χs →
    Finset.sum
      (Finset.filter (fun a : ℕ => (((a : ℤ) - s) % (e : ℤ)) = 0) (Finset.Icc 1 n))
      (fun a : ℕ => χ (a : ℤ)) =
    if d ∣ e ∧ Nat.gcd (Int.natAbs s) e = 1 then
      ((Nat.totient n : ℂ) / (Nat.totient e : ℂ)) * χs s
    else 0

end Audit.A3485s4
