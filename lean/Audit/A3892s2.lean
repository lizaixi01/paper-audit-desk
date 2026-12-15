import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3892s2

def rateLatency (R T t : ℝ) : ℝ :=
  max 0 (R * (t - T))

def packetSum (l : ℕ → ℝ) (m n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico m n, l k

structure FIFOData where
  R : ℝ
  T : ℝ
  c : ℝ
  l : ℕ → ℝ
  A : ℕ → ℝ
  Q : ℕ → ℝ
  I : ℝ → ℝ
  O : ℝ → ℝ

def IsPacketized (S : FIFOData) : Prop :=
  ∀ s : ℝ, ∃ m : ℕ,
    1 ≤ m ∧
    s ≤ S.A m ∧
    (m = 1 ∨ S.A (m - 1) < s) ∧
    S.I s = packetSum S.l 1 m

def OffersServiceCurve (S : FIFOData) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ s : ℝ,
    s ∈ Set.Icc 0 t ∧
    S.I s + rateLatency S.R S.T (t - s) ≤ S.O t

def claim_1 : Prop :=
  ∀ (S : FIFOData),
    0 < S.R →
    0 < S.c →
    S.R ≤ S.c →
    (∀ n : ℕ, 1 ≤ n → S.A n ≤ S.A (n + 1)) →
    (∀ n : ℕ, 1 ≤ n → S.Q n ≤ S.Q (n + 1)) →
    IsPacketized S →
    OffersServiceCurve S →
    (∀ n : ℕ, 1 ≤ n →
      S.O (S.Q n) = packetSum S.l 1 n) →
    ∀ n : ℕ, 1 ≤ n →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        rateLatency S.R S.T (S.Q n - S.A m) ≤
          packetSum S.l m n

end Audit.A3892s2
