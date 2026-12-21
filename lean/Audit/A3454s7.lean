import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s7

def hammingWeight {F : Type} [Field F] [DecidableEq F] {n : ℕ} (c : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => c i ≠ 0)).card

def hasMinDist {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (d : ℕ) : Prop :=
  (∀ c ∈ C, c ≠ 0 → d ≤ hammingWeight c) ∧
  ((C = ⊥ ∧ d = n + 1) ∨ (C ≠ ⊥ ∧ ∃ c ∈ C, c ≠ 0 ∧ hammingWeight c = d))

def stdGenMat {F : Type} [Field F] {k m : ℕ} (P : Matrix (Fin k) (Fin m) F) :
    Matrix (Fin k) (Fin (k + m)) F :=
  Matrix.of (fun i j =>
    Fin.addCases (motive := fun _ => F)
      (fun j1 : Fin k => if i = j1 then (1 : F) else 0)
      (fun j2 : Fin m => P i j2)
      j)

def rowSpace {F : Type} [Field F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) :
    Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (fun i : Fin k => G i))

def matMul {F : Type} [Field F] {k m l : ℕ}
    (A : Matrix (Fin k) (Fin m) F) (B : Matrix (Fin m) (Fin l) F) :
    Matrix (Fin k) (Fin l) F :=
  Matrix.of (fun i j => ∑ r : Fin m, A i r * B r j)

def isEuclideanSelfOrthogonal {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ c ∈ C, ∀ v ∈ C, ∑ i : Fin n, c i * v i = 0

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k m d : ℕ)
    (P : Matrix (Fin k) (Fin m) F) (C : Submodule F (Fin (k + m) → F)),
    C = rowSpace (stdGenMat P) →
    Module.finrank F C = k →
    hasMinDist C d →
    (isEuclideanSelfOrthogonal C ↔
      matMul P (Matrix.transpose P) = -(1 : Matrix (Fin k) (Fin k) F))

end Audit.A3454s7
