import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3070s8

structure Setup where
  p : Nat
  q : Nat
  r : Nat
  m : Nat
  s : Nat
  n1 : Nat
  n2 : Nat
  N1 : Nat
  N2 : Nat
  hp : Nat.Prime p
  hq : q = p ^ s
  hr : r = q ^ m
  hpos : 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < m ∧ 0 < s
  hn : 0 < n1 ∧ 0 < n2 ∧ 0 < N1 ∧ 0 < N2
  hN1 : r - 1 = n1 * N1
  hN2 : r - 1 = n2 * N2
  cardFq : Nat
  cardFr : Nat
  hcardFq : cardFq = q
  hcardFr : cardFr = r
  etaFr : Nat → Nat → ℝ
  etaFq : Nat → Nat → ℝ
  weightDistribution : ℝ → Nat

def N0 (S : Setup) : Nat :=
  (S.r - 1) / (S.q - 1)

def d1 (S : Setup) : Nat :=
  Nat.gcd (N0 S) S.N1

def d2 (S : Setup) : Nat :=
  Nat.gcd (N0 S) S.N2

def d (S : Setup) : Nat :=
  Nat.gcd ((N0 S * S.N2) / d2 S) S.N1

def claim_1 : Prop :=
  ∀ (S : Setup), Nat.gcd S.n1 S.n2 = 1 →
    S.weightDistribution 0 = 1 ∧
    S.weightDistribution (S.n1 * S.n2) = S.q - 1 ∧
    (∀ j, j < d2 S →
      S.weightDistribution
          (((S.q - 1) * S.n1 * S.n2 : ℝ) / S.q -
            ((S.q - 1) * d2 S * S.n1 : ℝ) /
              (S.q * S.N2) * S.etaFr (d2 S) j) =
        (S.r - 1) / d2 S) ∧
    (∀ j, j < S.N2 → ∀ k, k < S.N2 / d2 S →
      S.weightDistribution
          (((S.q - 1) * S.n1 * S.n2 : ℝ) / S.q -
            (S.n1 : ℝ) / S.q *
              ∑ i ∈ Finset.range (S.N2 / d2 S),
                S.etaFr S.N2 (N0 S * i + j) *
                S.etaFq (S.N2 / d2 S) (i + k)) =
        (d2 S * (S.q - 1) * (S.r - 1)) / S.N2 ^ 2) ∧
    (∀ j, j < d1 S →
      S.weightDistribution
          (((S.q - 1) * S.n1 * S.n2 : ℝ) / S.q -
            ((S.q - 1) * d1 S * S.n2 : ℝ) /
              (S.q * S.N1) * S.etaFr (d1 S) j) =
        (S.r - 1) / d1 S) ∧
    (∀ j, j < S.N1 → ∀ k, k < S.N1 / d1 S →
      S.weightDistribution
          (((S.q - 1) * S.n1 * S.n2 : ℝ) / S.q -
            (S.n2 : ℝ) / S.q *
              ∑ i ∈ Finset.range (S.N1 / d1 S),
                S.etaFr S.N1 (N0 S * i + j) *
                S.etaFq (S.N1 / d1 S) (i + k)) =
        (d1 S * (S.q - 1) * (S.r - 1)) / S.N1 ^ 2) ∧
    (∀ j, j < S.N2 → ∀ k, k < d S →
      S.weightDistribution
          (((S.q - 1) * S.n1 * S.n2 : ℝ) / S.q -
            ((S.q - 1) * d S * d2 S : ℝ) /
              (S.q * S.N1 * S.N2) *
              ∑ i ∈ Finset.range (S.N2 / d2 S),
                S.etaFr S.N2 (N0 S * i + j) *
                S.etaFr (d S) (N0 S * i + k)) =
        (S.r - 1) ^ 2 / (d S * S.N2)) ∧
    (∀ j, j < S.N1 → ∀ k, k < S.N2 →
      ∀ l, l < S.N1 * S.N2 / (d S * d2 S) →
      S.weightDistribution
          (((S.q - 1) * S.n1 * S.n2 : ℝ) / S.q -
            (1 : ℝ) / S.q *
              ∑ i ∈ Finset.range (S.N2 / d2 S),
                S.etaFr S.N2 (N0 S * i + k) *
                  ∑ i' ∈ Finset.range (S.N1 / d S),
                    S.etaFr S.N1
                        (N0 S * (i + (S.N2 / d2 S) * i') + j) *
                    S.etaFq (S.N1 * S.N2 / (d S * d2 S))
                        (i + (S.N2 / d2 S) * i' + l)) =
        (d S * d2 S * (S.q - 1) * (S.r - 1) ^ 2) /
          (S.N1 ^ 2 * S.N2 ^ 2))

end Audit.A3070s8
