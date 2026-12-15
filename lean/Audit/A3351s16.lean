import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3351s16

open Complex

/-- The q-th root of unity ξ = e^{2πi/q}. -/
noncomputable def rootOfUnityQ (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

/-- Aperiodic cross-correlation of two length-L sequences (as functions ℕ → ℤ). -/
noncomputable def corrSeq (q L : ℕ) (a b : ℕ → ℤ) (τ : ℤ) : ℂ :=
  if 0 ≤ τ ∧ τ < L then
    ∑ i ∈ Finset.range (L - τ.natAbs),
      (rootOfUnityQ q) ^ (a i - b (i + τ.natAbs))
  else if -L ≤ τ ∧ τ < 0 then
    ∑ i ∈ Finset.range (L - τ.natAbs),
      (rootOfUnityQ q) ^ (a (i + τ.natAbs) - b i)
  else 0

/-- Correlation between two (N,L) sequence sets (matrices). -/
noncomputable def ssCorr (q N L : ℕ) (A B : ℕ → ℕ → ℤ) (τ : ℤ) : ℂ :=
  ∑ n ∈ Finset.range N, corrSeq q L (A n) (B n) τ

/-- (M,N,L,Z)-Z-complementary code set. -/
def zccs (q M N L Z : ℕ) (fam : ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∀ i j, i < M → j < M → ∀ τ : ℤ,
    (i = j ∧ τ = 0 → ssCorr q N L (fam i) (fam j) τ = (N : ℂ) * L) ∧
    (i = j ∧ τ ≠ 0 ∧ 1 ≤ |τ| ∧ |τ| ≤ (Z - 1 : ℤ) →
      ssCorr q N L (fam i) (fam j) τ = 0) ∧
    (i ≠ j ∧ |τ| ≤ (Z - 1 : ℤ) →
      ssCorr q N L (fam i) (fam j) τ = 0)

/-- (M,N,L)-mutually orthogonal complementary sequence set. -/
def mocss (q M N L : ℕ) (fam : ℕ → ℕ → ℕ → ℤ) : Prop :=
  zccs q M N L L fam

/-- (M,L)-complete complementary code. -/
def ccc (q M L : ℕ) (fam : ℕ → ℕ → ℕ → ℤ) : Prop :=
  mocss q M M L fam

/-- The concatenated matrix C^m : the first M rows are A^m | B^m,
    the last M rows are A^m | (-B^m). -/
def concatMat (M L1 L2 : ℕ) (A B : ℕ → ℕ → ℕ → ℤ) (m n i : ℕ) : ℤ :=
  if n < M then
    (if i < L1 then A m n i else B m n (i - L1))
  else
    (if i < L1 then A m (n - M) i else -(B m (n - M) (i - L1)))

def claim_1 : Prop :=
  ∀ (q M L1 L2 : ℕ), 2 ≤ q →
    ∀ A B : ℕ → ℕ → ℕ → ℤ,
      (∀ m n i, 0 ≤ A m n i ∧ A m n i < q) →
      (∀ m n i, 0 ≤ B m n i ∧ B m n i < q) →
      ccc q M L1 A →
      ccc q M L2 B →
      mocss q M (2 * M) (L1 + L2)
        (fun m n i => concatMat M L1 L2 A B m n i)

end Audit.A3351s16
