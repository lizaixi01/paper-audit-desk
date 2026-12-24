import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9630s2

def IsFiniteDist {k : ℕ} (w : Fin k → ℝ) : Prop :=
  (∀ r : Fin k, 0 ≤ w r) ∧ (∑ r : Fin k, w r = 1)

def DistComputesWithProb {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → Bool) (p : ℝ) : Prop :=
  ∃ (k : ℕ) (w : Fin k → ℝ), IsFiniteDist w ∧
    ∃ (alice bob : Fin k → (Fin n → Bool) → Bool),
      ∀ x y : Fin n → Bool,
        p ≤ ∑ r : Fin k, if xor (alice r x) (bob r y) = f x y then w r else 0

def HasBoundedBias (f : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  ∃ p : ℝ, (1 : ℝ) / 2 < p ∧ ∀ n : ℕ, DistComputesWithProb (f n) p

def OneBitComputesWithProb {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → Bool) (p : ℝ) : Prop :=
  ∃ (k : ℕ) (w : Fin k → ℝ), IsFiniteDist w ∧
    ∃ (bobMsg : Fin k → (Fin n → Bool) → Bool)
      (aliceOut : Fin k → (Fin n → Bool) → Bool → Bool),
      ∀ x y : Fin n → Bool,
        p ≤ ∑ r : Fin k, if aliceOut r x (bobMsg r y) = f x y then w r else 0

def HasTrivialProbCC (f : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  ∃ p : ℝ, (1 : ℝ) / 2 < p ∧ ∀ n : ℕ, OneBitComputesWithProb (f n) p

def claim_1 : Prop :=
  ∀ f : (∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → Bool),
    HasBoundedBias f → HasTrivialProbCC f

end Audit.A9630s2
