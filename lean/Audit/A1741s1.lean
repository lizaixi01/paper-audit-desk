import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1741s1

def HasMaximumDegree {n : ℕ} (H : SimpleGraph (Fin n)) (Δ : ℕ) : Prop :=
  (∀ v, (H.neighborSet v).ncard ≤ Δ) ∧ ∃ v, (H.neighborSet v).ncard = Δ

def RamseyProperty {n : ℕ} (H : SimpleGraph (Fin n)) (N : ℕ) : Prop :=
  ∀ col : Fin N → Fin N → Bool,
    (∀ a b, a ≠ b → col a b = col b a) →
    ∃ (q : Bool) (f : Fin n → Fin N), Function.Injective f ∧
      ∀ u v, H.Adj u v → col (f u) (f v) = q

noncomputable def graphRamseyNumber {n : ℕ} (H : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact if h : ∃ N, 0 < N ∧ RamseyProperty H N then Nat.find h else 0

def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n Δ : ℕ) (H : SimpleGraph (Fin n)),
      1 ≤ n → 1 ≤ Δ → HasMaximumDegree H Δ →
      (graphRamseyNumber H : ℝ) ≤ (2 : ℝ) ^ (c * Δ * Real.logb 2 Δ) * n

end Audit.A1741s1
