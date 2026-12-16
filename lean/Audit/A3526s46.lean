import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s46

noncomputable def groundSet (n : ℕ) : Finset ℕ := Finset.Icc 1 n

noncomputable def initialSegment (m : ℕ) : Finset ℕ := Finset.Icc 1 m

noncomputable def familyA (i n k s : ℕ) : Finset (Finset ℕ) :=
  (Finset.powersetCard k (groundSet n)).filter fun A =>
    i ≤ (A ∩ initialSegment (i * (s + 1) - 1)).card

noncomputable def familyA0 (k s : ℕ) : Finset (Finset ℕ) :=
  Finset.powersetCard k (initialSegment (k * (s + 1) - 1))

noncomputable def noDisjointFamily (F : Finset (Finset ℕ)) (s : ℕ) : Prop :=
  ¬ ∃ M : Finset (Finset ℕ), M ⊆ F ∧ M.card = s + 1 ∧
    ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B

noncomputable def fractionalBoundLt (n : ℕ) (F : Finset (Finset ℕ)) (s : ℕ) : Prop :=
  ∀ w : Finset ℕ → ℝ,
    (∀ A ∈ F, 0 ≤ w A ∧ w A ≤ 1) →
    (∀ i ∈ groundSet n, ∑ A ∈ F.filter fun B => i ∈ B, w A ≤ 1) →
    ∑ A ∈ F, w A < (s : ℝ) + 1

noncomputable def sOfX (x : ℝ) (n : ℕ) : ℕ := Nat.floor (x * (n : ℝ))

noncomputable def asymptoticRatioA (k : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  ((Nat.choose n k - Nat.choose (n - sOfX x n) k : ℕ) : ℝ) /
    (Nat.choose n k : ℝ)

noncomputable def asymptoticRatioA0 (k : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  (Nat.choose (k * (sOfX x n + 1) - 1) k : ℝ) /
    (Nat.choose n k : ℝ)

noncomputable def claim_1 : Prop :=
  (∀ n k s : ℕ, 0 < n → 0 < k → 0 < s → k * (s + 1) ≤ n →
    noDisjointFamily (familyA 1 n k s) s ∧
    noDisjointFamily (familyA k n k s) s ∧
    fractionalBoundLt n (familyA 1 n k s) s ∧
    fractionalBoundLt n (familyA k n k s) s ∧
    (familyA 1 n k s).card = Nat.choose n k - Nat.choose (n - s) k ∧
    (familyA k n k s).card = Nat.choose (k * (s + 1) - 1) k ∧
    (familyA0 k s).card = Nat.choose (k * (s + 1) - 1) k ∧
    max (familyA 1 n k s).card (familyA k n k s).card =
      max (Nat.choose n k - Nat.choose (n - s) k)
        (Nat.choose (k * (s + 1) - 1) k)) ∧
  (∀ k : ℕ, ∀ x : ℝ, 2 ≤ k → 0 < x → x ≤ 1 / (k : ℝ) →
    Filter.Tendsto (asymptoticRatioA k x) Filter.atTop
        (nhds (1 - (1 - x) ^ k)) ∧
    Filter.Tendsto (asymptoticRatioA0 k x) Filter.atTop
        (nhds (((k : ℝ) * x) ^ k)) ∧
    Filter.Tendsto
      (fun n : ℕ => max (asymptoticRatioA k x n) (asymptoticRatioA0 k x n))
      Filter.atTop
      (nhds (max (1 - (1 - x) ^ k) (((k : ℝ) * x) ^ k))) ∧
    max (1 - (1 - x) ^ k) (((k : ℝ) * x) ^ k) =
      max (1 - (1 - x) ^ k) (((k : ℝ) * x) ^ k))

end Audit.A3526s46
