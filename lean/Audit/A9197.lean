import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9197

def completeSymmetric {F : Type*} [CommSemiring F] [Fintype F] {n : ℕ}
    (alpha : Fin n → F) (r : ℕ) : F :=
  ∑ e : Fin n → Fin (r + 1),
    if (∑ i : Fin n, (e i).val) = r then
      ∏ i : Fin n, alpha i ^ (e i).val
    else 0

def twistedGeneratorOne {F : Type*} [Field F] {n k ell : ℕ}
    (alpha : Fin n → F) (eta : Fin (ell + 1) → F) : Matrix (Fin k) (Fin n) F :=
  fun i j =>
    if i.val = k - 1 then
      alpha j ^ (k - 1) + ∑ t : Fin (ell + 1), eta t * alpha j ^ (k + t.val)
    else alpha j ^ i.val

def twistedCodeOne {F : Type*} [Field F] {n k ell : ℕ}
    (alpha : Fin n → F) (eta : Fin (ell + 1) → F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (fun i : Fin k => twistedGeneratorOne alpha eta i))

def grsCode {F : Type*} [Field F] {n k : ℕ}
    (beta w : Fin n → F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (fun i : Fin k => fun j : Fin n => w j * beta j ^ i.val))

def IsGRSCode {F : Type*} [Field F] {n k : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  ∃ beta w : Fin n → F,
    (∀ i j : Fin n, i ≠ j → beta i ≠ beta j) ∧
    (∀ i : Fin n, w i ≠ 0) ∧ C = grsCode (k := k) beta w

def claim_1 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → 0 < m →
  ∀ (F : Type*) [Field F] [Fintype F],
    Fintype.card F = p ^ m →
    ∀ (n k ell : ℕ) (alpha : Fin n → F) (eta : Fin (ell + 1) → F),
      2 ≤ k → k ≤ n → ell ≤ n - k - 1 →
      (∀ i j : Fin n, i ≠ j → alpha i ≠ alpha j) →
      eta ≠ 0 → eta (Fin.last ell) ≠ 0 →
      (((2 * k > n ∧ n > k + ell + 2 ∧
          1 + ∑ t : Fin (ell + 1), eta t * completeSymmetric alpha (t.val + 1) ≠ 0) ∨
        (2 * k > n ∧ n ≥ k + ell + 2 ∧ k + ell + 2 ≥ k + 3 ∧
          1 + ∑ t : Fin (ell + 1), eta t * completeSymmetric alpha (t.val + 1) = 0))) →
      ¬ IsGRSCode (k := k) (twistedCodeOne (k := k) alpha eta)

end Audit.A9197
