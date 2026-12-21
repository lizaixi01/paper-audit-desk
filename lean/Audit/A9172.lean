import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9172

def codeOfMatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (fun i => G i))

def IsEuclideanSO {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Prop :=
  ∀ x ∈ codeOfMatrix G, ∀ y ∈ codeOfMatrix G,
    ∑ i : Fin n, x i * y i = 0

def alphaSum {F : Type*} [Field F] {n : ℕ}
    (alpha : Fin n → F) : F :=
  ∑ i : Fin n, alpha i

def completeSymmetric2 {F : Type*} [Field F] {n : ℕ}
    (alpha : Fin n → F) : F :=
  (∑ i : Fin n, alpha i ^ 2) +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), alpha i * alpha j

def uValue {F : Type*} [Field F] {n : ℕ}
    (alpha : Fin n → F) (i : Fin n) : F :=
  ∏ j ∈ Finset.univ.erase i, (alpha i - alpha j)⁻¹

def twistedGenerator1 {F : Type*} [Field F] {n k : ℕ}
    (alpha v : Fin n → F) (eta0 eta1 : F) : Matrix (Fin k) (Fin n) F :=
  fun i j => v j * if i.val = k - 1 then
    alpha j ^ (k - 1) + eta0 * alpha j ^ k + eta1 * alpha j ^ (k + 1)
  else alpha j ^ i.val

def claim_1 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → 0 < m →
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F = p ^ m →
    ∀ (n k : ℕ) (alpha v : Fin n → F) (eta0 eta1 : F),
    2 ≤ k → k ≤ n →
    (∀ i j : Fin n, i ≠ j → alpha i ≠ alpha j) →
    (∀ i : Fin n, v i ≠ 0) → eta1 ≠ 0 →
    n = 2 * k + 1 →
    1 + eta0 * alphaSum alpha + eta1 * completeSymmetric2 alpha ≠ 0 →
    (∃ lambda : F, lambda ≠ 0 ∧
      ∀ i : Fin n, lambda * uValue alpha i = v i ^ 2) →
    IsEuclideanSO (twistedGenerator1 (n := n) (k := k) alpha v eta0 eta1) ↔
      2 * eta1 + eta0 ^ 2 + 2 * eta0 * eta1 * alphaSum alpha +
        eta1 ^ 2 * completeSymmetric2 alpha = 0

end Audit.A9172
