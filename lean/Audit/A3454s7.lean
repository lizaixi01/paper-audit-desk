import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s7

def codeOfGen {F : Type*} [Field F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range fun i j => G i j)

def euclideanDual {F : Type*} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  ⨅ c : C, Submodule.comap (∑ i, (c.1 i) • LinearMap.proj i) (⊥ : Submodule F F)

def selfOrthogonal {F : Type*} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  C ≤ euclideanDual C

def systematicGen {F : Type*} [Field F] {k n : ℕ} (P : Matrix (Fin k) (Fin (n - k)) F) : Matrix (Fin k) (Fin n) F :=
  Matrix.of fun i j => if h : j.val < k then (if i.val = j.val then 1 else 0) else P i ⟨j.val - k, by have hj := j.isLt; omega⟩

def hammingWeight {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (c : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => c i ≠ 0).card

def isNKdCode {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧ (∀ c ∈ C, c ≠ 0 → d ≤ hammingWeight c) ∧ ∃ c ∈ C, c ≠ 0 ∧ hammingWeight c = d

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p m : ℕ), Nat.Prime p → 0 < m → Fintype.card F = p ^ m → ∀ (n k d : ℕ) (P : Matrix (Fin k) (Fin (n - k)) F) (C : Submodule F (Fin n → F)), isNKdCode C k d → C = codeOfGen (systematicGen P) → (selfOrthogonal C ↔ P * P.transpose = -1)

end Audit.A3454s7
