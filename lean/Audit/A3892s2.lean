import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3892s2

def Packetized (I : ℝ → ℝ) (A : ℕ → ℝ) (l : ℕ → ℝ) : Prop :=
  ∀ t : ℝ, I t = ∑' i : ℕ, if A i < t then l i else 0

def OffersServiceCurve (I O : ℝ → ℝ) (β : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ∃ s : ℝ, s ∈ Set.Icc 0 t ∧ I s + β (t - s) ≤ O t

def claim_1 : Prop :=
  ∀ (A Q : ℕ → ℝ) (l : ℕ → ℝ) (I O β : ℝ → ℝ),
    (∀ n : ℕ, 0 ≤ l n) →
    (∀ i j : ℕ, i ≤ j → A i ≤ A j) →
    (∀ i j : ℕ, i ≤ j → Q i ≤ Q j) →
    (∀ n : ℕ, A n ≤ Q n) →
    Packetized I A l →
    OffersServiceCurve I O β →
    (∀ n : ℕ, O (Q n) = ∑ k ∈ Finset.range n, l k) →
    ∀ n : ℕ,
      ∃ m : ℕ, m ≤ n ∧
        β (Q n - A m) ≤ ∑ k ∈ Finset.Ico m n, l k

end Audit.A3892s2
