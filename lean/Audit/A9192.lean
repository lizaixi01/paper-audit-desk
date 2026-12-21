import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9192

def codeOfMatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (fun i => G i))

def uValue {F : Type*} [Field F] {n : ℕ}
    (alpha : Fin n → F) (i : Fin n) : F :=
  ∏ j ∈ Finset.univ.erase i, (alpha i - alpha j)⁻¹

def completeSymmetric {F : Type*} [Field F] {n : ℕ}
    (alpha : Fin n → F) (t : ℕ) : F :=
  ∑ e ∈ Finset.univ.filter (fun e : Fin n → Fin (t + 1) => ∑ i, (e i).val = t),
    ∏ i, alpha i ^ (e i).val

def twistedGeneratorGeneral {F : Type*} [Field F] {n k ell : ℕ}
    (alpha v : Fin n → F) (eta : Fin (ell + 1) → F) : Matrix (Fin k) (Fin n) F :=
  fun i j => v j * if i.val = k - 1 then
    alpha j ^ (k - 1) + ∑ t : Fin (ell + 1), eta t * alpha j ^ (k + t.val)
  else alpha j ^ i.val

def hammingWeight {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (x : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

def IsMDS {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  Module.finrank F C = k ∧
    (∀ x ∈ C, x ≠ 0 → n + 1 ≤ k + hammingWeight x) ∧
    (∃ x ∈ C, x ≠ 0 ∧ k + hammingWeight x = n + 1)

def IsLCD {F : Type*} {n : ℕ} [Field F] (C : Submodule F (Fin n → F)) : Prop :=
  ∀ x ∈ C, (∀ y ∈ C, ∑ i : Fin n, x i * y i = 0) → x = 0

def scaledWeights {F : Type*} [Field F] {n k : ℕ}
    (v : Fin n → F) (beta : F) : Fin n → F :=
  fun i => if i.val < k then v i else beta * v i

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
    ∀ (n k ell : ℕ) (alpha v : Fin n → F) (eta : Fin (ell + 1) → F),
      2 ≤ k → k ≤ n → ell ≤ n - k - 1 →
      (∀ i j : Fin n, i ≠ j → alpha i ≠ alpha j) →
      (∀ i : Fin n, v i ≠ 0) →
      (∃ t : Fin (ell + 1), eta t ≠ 0) → eta ⟨ell, by omega⟩ ≠ 0 →
      (∃ lambda : F, lambda ≠ 0 ∧ ∀ i : Fin n, lambda * uValue alpha i = v i ^ 2) →
      IsMDS (k := k) (codeOfMatrix (twistedGeneratorGeneral (n := n) (k := k) (ell := ell) alpha v eta)) →
      ((ell = 0 ∧ n = 2 * k ∧
          (∑ i : Fin n, alpha i) = 0 ∧ ringChar F = 2) ∨
       (ell = 1 ∧ n = 2 * k + 1 ∧
          1 + eta 0 * completeSymmetric alpha 1 + eta 1 * completeSymmetric alpha 2 ≠ 0 ∧
          2 * eta 1 + eta 0 ^ 2 + 2 * eta 0 * eta 1 * completeSymmetric alpha 1 +
            eta 1 ^ 2 * completeSymmetric alpha 2 = 0) ∨
       (ell = 1 ∧ n = 2 * k + 1 ∧
          1 + eta 0 * completeSymmetric alpha 1 + eta 1 * completeSymmetric alpha 2 = 0 ∧
          eta 0 ^ 2 + eta 0 * eta 1 * completeSymmetric alpha 1 + eta 1 = 0) ∨
       (1 ≤ ell ∧ n = 2 * k + ell + 1 ∧
          (∑ t : Fin (ell + 1), completeSymmetric alpha t.val *
            (∑ i : Fin (ell + 1), if h : t.val ≤ i.val then
              eta i * eta ⟨ell + t.val - i.val, by omega⟩ else 0)) = 0) ∨
       (n = 2 * k + 2 * ell + 2)) →
      ∀ beta : F, beta ≠ 0 → beta ≠ -1 → beta ≠ 1 →
        IsMDS (k := k) (codeOfMatrix (twistedGeneratorGeneral (n := n) (k := k) (ell := ell)
          alpha (scaledWeights (k := k) v beta) eta)) ∧
        IsLCD (codeOfMatrix (twistedGeneratorGeneral (n := n) (k := k) (ell := ell)
          alpha (scaledWeights (k := k) v beta) eta))

end Audit.A9192
