import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3892s2

def IsServiceCurveOf (β I O : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ I s + β (t - s) ≤ O t

def IsPacketizedInput (I : ℝ → ℝ) (A : ℕ → ℝ) (l : ℕ → ℝ) : Prop :=
  ∀ s : ℝ, ∃ m : ℕ, 1 ≤ m ∧ s ≤ A m ∧
    (∀ i : ℕ, 1 ≤ i → i < m → A i < s) ∧
    I s = ∑ i ∈ Finset.Ico 1 m, l i

def HasFIFOOutputBeforeTransmission (O : ℝ → ℝ) (Q : ℕ → ℝ) (l : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → O (Q n) = ∑ i ∈ Finset.Ico 1 n, l i

def claim_1 : Prop :=
  ∀ (β : ℝ → ℝ) (I O : ℝ → ℝ) (A Q l : ℕ → ℝ),
    Monotone β →
    Monotone A →
    (∀ n : ℕ, Q n ≤ Q (n + 1)) →
    (∀ n : ℕ, 0 ≤ l n) →
    IsServiceCurveOf β I O →
    IsPacketizedInput I A l →
    HasFIFOOutputBeforeTransmission O Q l →
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
      β (Q n - A m) ≤ ∑ k ∈ Finset.Ico m n, l k

end Audit.A3892s2
