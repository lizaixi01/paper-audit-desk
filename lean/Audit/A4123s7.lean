import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4123s7

def kSubsets (n k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powersetCard k

def isCrossIntersecting (A B : Finset (Finset ℕ)) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ B, (X ∩ Y).Nonempty

def compFam (n : ℕ) (B : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  B.image (fun Y => Finset.Icc 1 n \ Y)

def claim_1 : Prop :=
  ∀ (n k l r : ℕ), 1 ≤ k → 1 ≤ r → r ≤ l → k + l ≤ n →
    ∀ (c : ℝ), 0 < c →
      ∀ (A B : Finset (Finset ℕ)),
        A ⊆ kSubsets n k →
        B ⊆ kSubsets n l →
        isCrossIntersecting A B →
        (n - r).choose (l - r) ≤ B.card →
        B.card ≤ (n - 1).choose (l - 1) →
        let m1 : ℝ := (n.choose k : ℝ) - ((n - r).choose k : ℝ) + c * ((n - r).choose (l - r) : ℝ)
        let m2 : ℝ := ((n - 1).choose (k - 1) : ℝ) + c * ((n - 1).choose (l - 1) : ℝ)
        ((A.card : ℝ) + c * (B.card : ℝ) ≤ max m1 m2) ∧
        (((A.card : ℝ) + c * (B.card : ℝ) = max m1 m2) ↔
          (m1 ≥ m2 ∧ k + l < n ∧
            A = (kSubsets n k).filter (fun S => (Finset.Icc 1 r ∩ S).Nonempty) ∧
            B = (kSubsets n l).filter (fun S => Finset.Icc 1 r ⊆ S)) ∨
          (m1 ≤ m2 ∧ k + l < n ∧
            A = (kSubsets n k).filter (fun S => 1 ∈ S) ∧
            B = (kSubsets n l).filter (fun S => 1 ∈ S)) ∨
          (n = k + l ∧ c < 1 ∧ B.card = (n - r).choose (l - r) ∧
            A = kSubsets n k \ compFam n B) ∨
          (n = k + l ∧ c = 1 ∧ (n - r).choose (l - r) ≤ B.card ∧ B.card ≤ (n - 1).choose (l - 1) ∧
            A = kSubsets n k \ compFam n B) ∨
          (n = k + l ∧ c > 1 ∧ B.card = (n - 1).choose (l - 1) ∧
            A = kSubsets n k \ compFam n B))

end Audit.A4123s7
