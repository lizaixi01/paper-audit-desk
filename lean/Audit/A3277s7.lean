import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3277s7

def digitBase (M a i : ℕ) : ℕ := a / M ^ i % M

def constructionA (n M : ℕ) : Set ℕ :=
  {a | a < M ^ n ∧ ∀ i : ℕ, i < n → digitBase M a i ∈ ({0, 2, 3, 4} : Set ℕ)}

def constructionB (n M : ℕ) : Set ℕ :=
  {b | b < M ^ n ∧ ∀ i : ℕ, i < n → digitBase M b i ∈ ({0, 1, 2, 3} : Set ℕ)}

def constructionC (n M : ℕ) : Set ℕ :=
  {c | c < M ^ n ∧ ∀ i : ℕ, i < n → digitBase M c i ∈ ({2, 3, 4, 5} : Set ℕ)}

def constructionD (n M : ℕ) : Set ℕ :=
  {d | d < M ^ n ∧ ∀ i : ℕ, i < n → digitBase M d i ∈ ({4, 5, 6, 8} : Set ℕ)}

def constructionG (n M : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 < M ^ n ∧ p.2 < M ^ n ∧
    ∀ i : ℕ, i < n →
      (digitBase M p.1 i, digitBase M p.2 i) ∈
        ({(4, 0), (2, 1), (3, 1), (4, 1), (0, 2), (2, 2), (0, 3), (2, 3)} :
          Set (ℕ × ℕ))}

def claim_1 : Prop :=
  ∀ n M : ℕ, 8 < M →
    let N := 4 ^ n
    (constructionA n M).ncard ≤ N ∧
    (constructionB n M).ncard ≤ N ∧
    (constructionC n M).ncard ≤ N ∧
    (constructionD n M).ncard ≤ N ∧
    (fun p : ℕ × ℕ => p.1 + p.2) '' constructionG n M ⊆ constructionC n M ∧
    (fun p : ℕ × ℕ => p.1 + 2 * p.2) '' constructionG n M ⊆ constructionD n M ∧
    (((fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) '' constructionG n M).ncard : ℝ) =
      (N : ℝ) ^ (Real.log 8 / Real.log 4)

end Audit.A3277s7
