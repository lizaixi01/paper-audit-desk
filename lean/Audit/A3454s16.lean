import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s16

def codeOf {k n : ℕ} {F : Type*} [Field F] (G : Matrix (Fin k) (Fin n) F) : Submodule F (Fin n → F) :=
  LinearMap.range (Matrix.mulVecLin G.transpose)
def genMat {k n : ℕ} {F : Type*} [Field F] (α : F) (P : Matrix (Fin k) (Fin (n - k)) F) : Matrix (Fin k) (Fin n) F :=
  Matrix.of fun i j => if h : j.val < k then (if i.val = j.val then 1 else 0) else α * P i ⟨j.val - k, by have hj := j.isLt; omega⟩
def isNKd {n k d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F] (C : Submodule F (Fin n → F)) : Prop :=
  Module.finrank F C = k ∧ (∀ c ∈ C, c ≠ 0 → d ≤ (Finset.univ.filter fun i => c i ≠ 0).card) ∧ ∃ c ∈ C, c ≠ 0 ∧ (Finset.univ.filter fun i => c i ≠ 0).card = d
def isHermLCD {n : ℕ} {F : Type*} [Field F] (q : ℕ) (C : Submodule F (Fin n → F)) : Prop :=
  ∀ x, x ∈ C → (∀ c ∈ C, ∑ i, x i * (c i) ^ q = 0) → x = 0
def claim_1 : Prop :=
  ∀ (p m n k d : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F], p.Prime → 0 < m → Fintype.card F = (p ^ m) ^ 2 → k ≤ p ^ m - 2 → ∀ P : Matrix (Fin k) (Fin (n - k)) F, isNKd (k := k) (d := d) (codeOf (genMat (1 : F) P)) → ∃ α : F, α ≠ 0 ∧ isNKd (k := k) (d := d) (codeOf (genMat α P)) ∧ isHermLCD (p ^ m) (codeOf (genMat α P))

end Audit.A3454s16
