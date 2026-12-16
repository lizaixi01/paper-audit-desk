import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s36

structure LineSpectra where
  signedEigenvalues : List ℝ
  signedLaplacianEigenvalues : List ℝ
  unsignedEigenvalues : List ℝ
  unsignedLaplacianEigenvalues : List ℝ

noncomputable def countValue (xs : List ℝ) (a : ℝ) : ℕ :=
  (xs.filter fun x => x = a).length

def eigenValue (xs : List ℝ) (i : ℕ) : ℝ :=
  xs[i]!

def graphEnergy (xs : List ℝ) : ℝ :=
  (xs.map fun x => |x|).sum

def claim_1 : Prop :=
  ∀ (n m c cb : ℕ) (k : ℝ) (lambda : List ℝ)
    (S : LineSpectra),
    0 < k →
    lambda.length = n →
    S.signedEigenvalues.length = S.signedLaplacianEigenvalues.length →
    S.unsignedEigenvalues.length = S.signedEigenvalues.length →
    S.unsignedLaplacianEigenvalues.length = S.signedEigenvalues.length →
    (∀ i : ℕ, i < cb → eigenValue lambda i = -k) →
    (∀ i : ℕ, cb ≤ i → i < n - c →
      -k < eigenValue lambda i ∧ eigenValue lambda i < k) →
    (∀ i : ℕ, n - c ≤ i → i < n → eigenValue lambda i = k) →
    countValue S.signedEigenvalues (-(2 * k - 2)) = c →
    (∀ i : ℕ, cb ≤ i → i < n - c →
      -(2 * k - 2) < 2 - k - eigenValue lambda i ∧
      2 - k - eigenValue lambda i < 2) →
    countValue S.signedEigenvalues 2 = m - n + cb →
    countValue S.signedLaplacianEigenvalues (4 * k - 4) = c →
    (∀ i : ℕ, c ≤ i → i < n - cb →
      4 * k - 4 > 3 * k - 4 + eigenValue lambda i ∧
      3 * k - 4 + eigenValue lambda i > 2 * k - 4) →
    countValue S.signedLaplacianEigenvalues (2 * k - 4) = m - n + cb →
    graphEnergy S.signedEigenvalues =
      (∑ i ∈ Finset.range (n - cb),
        |eigenValue lambda i + k - 2|) + 2 * ((m : ℝ) - n + cb) →
    graphEnergy S.signedLaplacianEigenvalues =
      graphEnergy S.signedEigenvalues →
    countValue S.unsignedEigenvalues (2 * k - 2) = c →
    (∀ i : ℕ, cb ≤ i → i < n - c →
      2 * k - 2 > k - 2 + eigenValue lambda (n - c + 1 + i) ∧
      k - 2 + eigenValue lambda (n - c + 1 + i) > -2) →
    countValue S.unsignedEigenvalues (-2) = m - n + cb →
    countValue S.unsignedLaplacianEigenvalues 0 = c →
    (∀ i : ℕ, c ≤ i → i < n - cb →
      0 < k - eigenValue lambda (c + 1 + i) ∧
      k - eigenValue lambda (c + 1 + i) < 2 * k) →
    countValue S.unsignedLaplacianEigenvalues (2 * k) = m - n + cb →
    graphEnergy S.unsignedEigenvalues = graphEnergy S.signedEigenvalues

end Audit.A3636s36
