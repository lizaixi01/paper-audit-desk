import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2787s11

noncomputable def denumerant (k : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.card {x : Fin k → ℕ // ∑ i : Fin k, x i * a (i.val + 1) = n}

noncomputable def Sp (k : ℕ) (a : ℕ → ℕ) (p : ℕ) : Set ℕ :=
  {n : ℕ | denumerant k a n > p}

noncomputable def apery (k : ℕ) (a : ℕ → ℕ) (p : ℕ) (i : ℕ) : ℕ :=
  sInf {n : ℕ | n % a 1 = i ∧ n ∈ Sp k a p ∧
    ((n : ℤ) - (a 1 : ℤ)) ∉ (fun w : ℕ => (w : ℤ)) '' Sp k a p}

noncomputable def powerSum (k : ℕ) (a : ℕ → ℕ) (p : ℕ) (μ : ℕ) : ℝ :=
  ∑' n : ℕ, if denumerant k a n ≤ p then (n : ℝ) ^ μ else 0

def claim_1 : Prop :=
  ∀ (k : ℕ) (a : ℕ → ℕ) (p : ℕ),
    2 ≤ k →
    (∀ i ∈ Finset.Icc 1 k, 0 < a i) →
    Finset.gcd (Finset.Icc 1 k) a = 1 →
    (∀ i ∈ Finset.Icc 1 k, a 1 ≤ a i) →
    powerSum k a p 6 =
      (1 / (7 * (a 1 : ℝ))) * ∑ i ∈ Finset.Icc 1 (a 1 - 1), (apery k a p i : ℝ) ^ 7
      - (1 / 2) * ∑ i ∈ Finset.Icc 1 (a 1 - 1), (apery k a p i : ℝ) ^ 6
      + ((a 1 : ℝ) / 2) * ∑ i ∈ Finset.Icc 1 (a 1 - 1), (apery k a p i : ℝ) ^ 5
      - ((a 1 : ℝ) ^ 3 / 6) * ∑ i ∈ Finset.Icc 1 (a 1 - 1), (apery k a p i : ℝ) ^ 3
      + ((a 1 : ℝ) ^ 5 / 42) * ∑ i ∈ Finset.Icc 1 (a 1 - 1), (apery k a p i : ℝ)

end Audit.A2787s11
