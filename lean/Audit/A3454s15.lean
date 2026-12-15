import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s15

def codeGen {F : Type} [Field F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) :
    Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (fun i : Fin k => fun j : Fin n => G i j))

def genMat {F : Type} [Field F] {k n : ℕ} (hk : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) F) (α : F) : Matrix (Fin k) (Fin n) F :=
  Matrix.reindex (Equiv.refl (Fin k))
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hk)))
    (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) (α • P))

def weight {F : Type} [Field F] [DecidableEq F] {n : ℕ} (v : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def IsNKD {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧
    (∀ v : Fin n → F, v ∈ C → v ≠ 0 → d ≤ weight v) ∧
    ((∃ v : Fin n → F, v ∈ C ∧ v ≠ 0 ∧ weight v = d) ∨ k = 0)

def IsHermLCD {F : Type} [Field F] {n : ℕ} (q : ℕ)
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ v : Fin n → F, v ∈ C →
    (∀ c : Fin n → F, c ∈ C → ∑ i : Fin n, v i * (c i) ^ q = 0) → v = 0

def Spec {F : Type} [Field F] {k : ℕ} (A : Matrix (Fin k) (Fin k) F) : Set F :=
  {lam | ∃ v : Fin k → F, v ≠ 0 ∧ Matrix.mulVec A v = lam • v}

def conjMat {F : Type} [Field F] (q : ℕ) {k l : ℕ}
    (P : Matrix (Fin k) (Fin l) F) : Matrix (Fin k) (Fin l) F :=
  fun i j => (P i j) ^ q

def claim_1 : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (m : ℕ), 0 < m →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F = (p ^ m) ^ 2 →
  ∀ (n k d : ℕ) (hk : k ≤ n) (P : Matrix (Fin k) (Fin (n - k)) F),
    IsNKD (codeGen (genMat hk P 1)) k d →
  ∀ α : F, α ≠ 0 →
    ((IsNKD (codeGen (genMat hk P α)) k d ∧
      IsHermLCD (p ^ m) (codeGen (genMat hk P α))) ↔
    (-(α * α ^ (p ^ m))⁻¹ ∉ Spec (P * (conjMat (p ^ m) P).transpose)))

end Audit.A3454s15
