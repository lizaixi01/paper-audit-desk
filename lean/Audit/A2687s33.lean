import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2687s33

open scoped Topology


def CounterParams (c x : ℝ) (n j m : ℕ) : Prop :=
  0 < j ∧
  j ≤ n ∧
  3 * n ≤ 4 * j ∧
  0 < m ∧
  Nat.gcd m j = 1 ∧
  Real.rpow x c / (n : ℝ) ≤ (m : ℝ) ∧
  (m : ℝ) ≤ (4 * Real.rpow x c) / (3 * (n : ℝ))

def CounterSet (c x : ℝ) (n p : ℕ) : Set ℕ :=
  {v : ℕ | ∃ j m : ℕ,
    CounterParams c x n j m ∧
    v = (Nat.factorial n / j) * p * m}

noncomputable def dividingCount (S : Set ℕ) (d : ℕ) : ℕ :=
  Set.ncard {v : ℕ | v ∈ S ∧ d ∣ v}

def AsympAtTop (f g : ℕ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ᶠ i in Filter.atTop, a * g i ≤ f i ∧ f i ≤ b * g i

def claim_1 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 →
    ∃ (X : ℕ → ℝ) (N P : ℕ → ℕ),
      Filter.Tendsto X Filter.atTop Filter.atTop ∧
      Filter.Tendsto
        (fun i : ℕ => (N i : ℝ) / Real.log (Real.log (X i)))
        Filter.atTop (𝓝 (1 : ℝ)) ∧
      (∀ i : ℕ, Nat.Prime (P i)) ∧
      (∀ᶠ i in Filter.atTop,
        Real.rpow (X i) (1 - c) * (N i : ℝ) ^ 2 / (Nat.factorial (N i) : ℝ) ≤ (P i : ℝ) ∧
        (P i : ℝ) ≤ ((9 : ℝ) / 8) * Real.rpow (X i) (1 - c) * (N i : ℝ) ^ 2 / (Nat.factorial (N i) : ℝ) ∧
        Real.rpow (X i) (1 - c) ≤
          ((P i : ℝ) * (Nat.factorial (N i) : ℝ)) / ((N i : ℝ) ^ 2) ∧
        (∀ v : ℕ, v ∈ CounterSet c (X i) (N i) (P i) →
          X i ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * X i) ∧
        (∀ j1 m1 j2 m2 : ℕ,
          CounterParams c (X i) (N i) j1 m1 →
          CounterParams c (X i) (N i) j2 m2 →
          Nat.gcd
            ((Nat.factorial (N i) / j1) * (P i) * m1)
            ((Nat.factorial (N i) / j2) * (P i) * m2) =
          (P i * Nat.factorial (N i) * Nat.gcd m1 m2) / Nat.lcm j1 j2) ∧
        (∀ v1 : ℕ, v1 ∈ CounterSet c (X i) (N i) (P i) →
          ∀ v2 : ℕ, v2 ∈ CounterSet c (X i) (N i) (P i) →
            Real.rpow (X i) (1 - c) ≤ (Nat.gcd v1 v2 : ℝ))) ∧
      AsympAtTop
        (fun i : ℕ => (Set.ncard (CounterSet c (X i) (N i) (P i)) : ℝ))
        (fun i : ℕ => Real.rpow (X i) c) ∧
      ¬ ∃ K rho : ℝ, 0 < K ∧ 0 < rho ∧
        ∀ᶠ i in Filter.atTop,
          ∃ d : ℕ, 0 < d ∧
            K * Real.rpow (X i) (1 - c) ≤ (d : ℝ) ∧
            rho * (Set.ncard (CounterSet c (X i) (N i) (P i)) : ℝ) ≤
              (dividingCount (CounterSet c (X i) (N i) (P i)) d : ℝ)

end Audit.A2687s33
