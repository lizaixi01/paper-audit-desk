import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s11

def foldGcd : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, f => Nat.gcd (f 0) (foldGcd m (fun i : Fin m => f i.succ))

def inducedMod (n d : ℕ) (χ : MulChar (ZMod n) Complex) : Prop :=
  d ∣ n ∧ ∃ ψ : MulChar (ZMod d) Complex,
    ∀ a : ℕ, Nat.Coprime a n → χ (a : ZMod n) = ψ (a : ZMod d)

def isConductor (n d : ℕ) (χ : MulChar (ZMod n) Complex) : Prop :=
  inducedMod n d χ ∧ ∀ d' : ℕ, inducedMod n d' χ → d ≤ d'

def claim_1 : Prop :=
  ∀ (n d k : ℕ), 0 < n → d ∣ n → ∀ (χ : MulChar (ZMod n) Complex),
    isConductor n d χ →
      Finset.sum (Finset.Icc 1 n) (fun a =>
        Finset.sum (Finset.univ : Finset (Fin k → Fin n)) (fun b =>
          (Nat.gcd (a - 1) (Nat.gcd (foldGcd k (fun ℓ : Fin k => (b ℓ).val + 1)) n) : Complex) *
            χ (a : ZMod n))) =
      (Nat.totient n : Complex) *
        Finset.sum (Nat.divisors (n / d)) (fun t => (t : Complex) ^ k)

end Audit.A3485s11
