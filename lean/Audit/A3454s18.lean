import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s18

def weightFun {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [DecidableEq K]
    (v : ι → K) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

def codeOf {ι : Type} {k : ℕ} {K : Type} [Field K]
    (G : Matrix (Fin k) ι K) : Submodule K (ι → K) :=
  Submodule.span K (Set.range fun i j => G i j)

def origMat {K : Type} [Field K] {k t : ℕ}
    (P : Matrix (Fin k) (Fin t) K) : Matrix (Fin k) (Fin k ⊕ Fin t) K :=
  Matrix.fromCols 1 P

def blockMat {K : Type} [Field K] {k t : ℕ}
    (P : Matrix (Fin k) (Fin t) K) (α : K) : Matrix (Fin k) (Fin k ⊕ Fin t) K :=
  Matrix.fromCols 1 (α • P)

def inHermitianDual {ι : Type} [Fintype ι] {K : Type} [Field K]
    (q : ℕ) (C : Submodule K (ι → K)) (b : ι → K) : Prop :=
  ∀ c : ι → K, c ∈ C → ∑ i, b i * (c i) ^ q = 0

def IsHermitianSelfOrthogonal {ι : Type} [Fintype ι] {K : Type} [Field K]
    (q : ℕ) (C : Submodule K (ι → K)) : Prop :=
  ∀ c : ι → K, c ∈ C → inHermitianDual q C c

def IsHermitianLCD {ι : Type} [Fintype ι] {K : Type} [Field K]
    (q : ℕ) (C : Submodule K (ι → K)) : Prop :=
  ∀ b : ι → K, b ∈ C → inHermitianDual q C b → b = 0

def IsNKDCode {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [DecidableEq K]
    (C : Submodule K (ι → K)) (n k d : ℕ) : Prop :=
  Fintype.card ι = n ∧ Module.finrank K C = k ∧
    (∀ c : ι → K, c ∈ C → c ≠ 0 → d ≤ weightFun c) ∧
    ∃ c : ι → K, c ∈ C ∧ c ≠ 0 ∧ weightFun c = d

def IsPrimitiveElement {K : Type} [Field K] (γ : K) : Prop :=
  γ ≠ 0 ∧ ∀ x : K, x ≠ 0 → ∃ i : ℕ, γ ^ i = x

def claim_1 : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (m : ℕ), 0 < m →
  ∀ (n k d : ℕ), k ≤ n →
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p],
    Fintype.card K = (p ^ m) ^ 2 →
  ∀ (P : Matrix (Fin k) (Fin (n - k)) K) (γ : K), IsPrimitiveElement γ →
    IsNKDCode (codeOf (origMat P)) n k d →
    IsHermitianSelfOrthogonal (p ^ m) (codeOf (origMat P)) →
  ∀ α : K, α ≠ 0 →
    (∀ i : ℕ, i ≤ p ^ m → α ≠ γ ^ ((p ^ m - 1) * i)) →
    IsNKDCode (codeOf (blockMat P α)) n k d ∧
    IsHermitianLCD (p ^ m) (codeOf (blockMat P α))

end Audit.A3454s18
