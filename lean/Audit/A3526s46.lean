import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s46

open Finset

/-- The initial segment {1, ..., t} of [n], represented inside `Fin n`. -/
def initSeg (n t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (i : ℕ) < t)

/-- The family of all k-element subsets of [n]. -/
def ksets (n k : ℕ) : Finset (Finset (Fin n)) :=
  powersetCard k (Finset.univ : Finset (Fin n))

/-- The family A_1(n,k,s) = {A ∈ {[n] choose k} : |A ∩ [s]| ≥ 1}. -/
def famA (n k s : ℕ) : Finset (Finset (Fin n)) :=
  (ksets n k).filter (fun A => 1 ≤ (A ∩ initSeg n s).card)

/-- The family A_k(n,k,s) = {A ∈ {[n] choose k} : |A ∩ [k(s+1)-1]| ≥ k}. -/
def famAk (n k s : ℕ) : Finset (Finset (Fin n)) :=
  (ksets n k).filter
    (fun A => k ≤ (A ∩ initSeg n (k * (s + 1) - 1)).card)

/-- A collection of pairwise disjoint sets. -/
def isMatching {n : ℕ} (M : Finset (Finset (Fin n))) : Prop :=
  (M : Set (Finset (Fin n))).PairwiseDisjoint (fun A => (A : Set (Fin n)))

/-- `F` has no matching of size `s + 1`, i.e. `ν(F) ≤ s`. -/
def matchBound (n s : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ M : Finset (Finset (Fin n)), M ⊆ F → isMatching M → M.card ≤ s

/-- A weight function `w` is a fractional matching (on all subsets of `[n]]). -/
def isFracMatch {n : ℕ} (w : Finset (Fin n) → ℝ) : Prop :=
  (∀ A : Finset (Fin n), 0 ≤ w A ∧ w A ≤ 1) ∧
    (∀ i : Fin n, ∑ A : Finset (Fin n), (if i ∈ A then w A else 0) ≤ 1)

/-- `F` has no fractional matching of size `s + 1` or more, i.e. `ν*(F) ≤ s`. -/
def fracBound {n : ℕ} (s : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ w : Finset (Fin n) → ℝ, isFracMatch w →
    ∑ A : Finset (Fin n), (if A ∈ F then w A else 0) ≤ s

def claim_1 : Prop :=
  -- Integral EMC: the lower bound is attained by both candidate families.
  (∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n →
    matchBound n s (famA n k s) ∧ (famA n k s).card = n.choose k - (n - s).choose k) ∧
  (∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n →
    matchBound n s (famAk n k s) ∧ (famAk n k s).card = (k * (s + 1) - 1).choose k) ∧
  -- Fractional EMC: the lower bound is attained by both candidate families.
  (∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n →
    fracBound s (famA n k s) ∧ (famA n k s).card = n.choose k - (n - s).choose k) ∧
  (∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n →
    fracBound s (famAk n k s) ∧ (famAk n k s).card = (k * (s + 1) - 1).choose k) ∧
  -- Asymptotic (fractional) EMC: for x ≤ 1/k and n with xn ∈ ℕ, both lower bounds
  -- max{1-(1-x)^k, (kx)^k} · |[n] choose k| are (asymptotically) attained.
  (∀ k : ℕ, 2 ≤ k → ∀ x : ℝ, 0 < x → x ≤ 1 / (k : ℝ) →
    ∀ n s : ℕ, x * n = s → k * (s + 1) ≤ n →
      matchBound n s (famA n k s) ∧ fracBound s (famA n k s) ∧
      matchBound n s (famAk n k s) ∧ fracBound s (famAk n k s))

end Audit.A3526s46
