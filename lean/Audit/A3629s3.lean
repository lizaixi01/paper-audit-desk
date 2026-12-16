import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s3

def rowSum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), M i j

def rowSumAt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m a : ℕ) : ℝ :=
  if ha : a < n then rowSum M m ⟨a, ha⟩ else 0

def adjEntry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (i j : Fin n) : ℝ :=
  if i = j then rowSum M m i else -M i j

def adjAt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m a b : ℕ) : ℝ :=
  if ha : a < n then
    if hb : b < n then adjEntry M m ⟨a, ha⟩ ⟨b, hb⟩ else 0
  else 0

def llEntry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (i j : Fin n) : ℝ :=
  M i j - (if i = j then rowSum M m i else 0)

def llAt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m a b : ℕ) : ℝ :=
  if ha : a < n then
    if hb : b < n then llEntry M m ⟨a, ha⟩ ⟨b, hb⟩ else 0
  else 0

def entryAt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a b : ℕ) : ℝ :=
  if ha : a < n then
    if hb : b < n then M ⟨a, ha⟩ ⟨b, hb⟩ else 0
  else 0

def IsLoopy {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : Prop :=
  (∀ i j : Fin n, i.val < m → j.val < m → M i j = M j i) ∧
  (∀ i j : Fin n, i.val < m → j.val < m → i ≠ j → M i j ≤ 0) ∧
  (∀ i : Fin n, i.val < m → 0 ≤ rowSum M m i)

def IsIrreducible {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen (fun a b : Fin n => a ≠ b ∧ M a b ≠ 0) i j

noncomputable def kronStep {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if h : m - 1 < n ∧ i.val < m - 1 ∧ j.val < m - 1 then
      M i j - M i ⟨m - 1, h.1⟩ * M j ⟨m - 1, h.1⟩ / M ⟨m - 1, h.1⟩ ⟨m - 1, h.1⟩
    else 0

noncomputable def iterKron {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => Q
  | l + 1 => kronStep (iterKron Q l) (n - l)

def embInt {n s : ℕ} (p : Fin (n - s)) : Fin n :=
  ⟨s + p.val, by have hp := p.isLt; omega⟩

def interiorMat {n s : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n - s)) (Fin (n - s)) ℝ :=
  fun p q => Q (embInt p) (embInt q)

noncomputable def qredEntry {n s : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  Q i j - ∑ p : Fin (n - s), ∑ q : Fin (n - s),
    Q i (embInt p) * (interiorMat (s := s) Q)⁻¹ p q * Q (embInt q) j

noncomputable def qredAt {n s : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (a b : ℕ) : ℝ :=
  if ha : a < n then
    if hb : b < n then qredEntry (s := s) Q ⟨a, ha⟩ ⟨b, hb⟩ else 0
  else 0

noncomputable def claim_1 : Prop :=
  ∀ (n s : ℕ), 2 ≤ s → s < n →
  ∀ Q : Matrix (Fin n) (Fin n) ℝ,
    IsLoopy Q n → IsIrreducible Q →
    (∀ l : ℕ, 1 ≤ l → l ≤ n - s →
      entryAt (iterKron Q (l - 1)) (n - l) (n - l) ≠ 0) ∧
    (∀ l : ℕ, l ≤ n - s → IsLoopy (iterKron Q l) (n - l)) ∧
    ((∃ i : Fin n, i.val < n ∧ 0 < rowSum Q n i) →
      ∀ l : ℕ, 1 ≤ l → l ≤ n - s →
        ∃ i : ℕ, i < n - l ∧ 0 < rowSumAt (iterKron Q l) (n - l) i) ∧
    ((∀ i : Fin n, rowSum Q n i = 0) →
      ∀ l : ℕ, l ≤ n - s → ∀ i : ℕ, i < n - l →
        rowSumAt (iterKron Q l) (n - l) i = 0) ∧
    (∀ i j : ℕ, i < s → j < s →
      qredAt (s := s) Q i j = entryAt (iterKron Q (n - s)) i j) ∧
    (∀ l : ℕ, 1 ≤ l → l ≤ n - s → ∀ i : ℕ, i < n - l →
      rowSumAt (iterKron Q l) (n - l) i =
        adjAt (iterKron Q l) (n - l) i i ∧
      ((adjAt (iterKron Q (l - 1)) (n - (l - 1)) (n - l) (n - l) = 0 →
        adjAt (iterKron Q l) (n - l) i i =
          adjAt (iterKron Q (l - 1)) (n - (l - 1)) i i) ∧
       (0 < adjAt (iterKron Q (l - 1)) (n - (l - 1)) (n - l) (n - l) →
        adjAt (iterKron Q l) (n - l) i i =
          adjAt (iterKron Q (l - 1)) (n - (l - 1)) i i +
            adjAt (iterKron Q (l - 1)) (n - (l - 1)) i (n - l) *
              (1 - llAt (iterKron Q (l - 1)) (n - (l - 1)) (n - l) (n - l) /
                (llAt (iterKron Q (l - 1)) (n - (l - 1)) (n - l) (n - l) +
                  adjAt (iterKron Q (l - 1)) (n - (l - 1)) (n - l) (n - l))))))

end Audit.A3629s3
