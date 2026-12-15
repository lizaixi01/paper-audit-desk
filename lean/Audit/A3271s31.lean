import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s31

noncomputable def currentCorrelations {n m : ℕ}
    (X : Fin n → Fin m → ℝ) (y mu : Fin n → ℝ) : Fin m → ℝ :=
  fun j => ∑ i, X i j * (y i - mu i)

noncomputable def signedActiveCovariates {n m : ℕ}
    (X : Fin n → Fin m → ℝ) (c : Fin m → ℝ) (A : Finset (Fin m)) :
    Fin n → Fin m → ℝ :=
  fun i j => if j ∈ A then Real.sign (c j) * X i j else X i j

noncomputable def gramMatrix {n m : ℕ} (X : Fin n → Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun j k => ∑ i, X i j * X i k

noncomputable def equiangularScale {n m : ℕ} (X : Fin n → Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin m, ∑ k : Fin m, (gramMatrix X)⁻¹ j k)⁻¹

noncomputable def equiangularWeights {n m : ℕ} (X : Fin n → Fin m → ℝ) : Fin m → ℝ :=
  fun j => equiangularScale X * ∑ k, (gramMatrix X)⁻¹ j k

noncomputable def equiangularVector {n m : ℕ} (X : Fin n → Fin m → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, X i j * equiangularWeights X j

noncomputable def innerProductVector {n m : ℕ}
    (X : Fin n → Fin m → ℝ) (XA : Fin n → Fin m → ℝ) : Fin m → ℝ :=
  fun j => ∑ i, X i j * equiangularVector XA i

noncomputable def joiningCandidates {n m : ℕ}
    (X : Fin n → Fin m → ℝ) (XA : Fin n → Fin m → ℝ)
    (A : Finset (Fin m)) (c : Fin m → ℝ) (C : ℝ) : Set ℝ :=
  {g | ∃ j : Fin m, j ∉ A ∧ g > 0 ∧
    (g = (C - c j) / (equiangularScale XA - innerProductVector X XA j) ∨
     g = (C + c j) / (equiangularScale XA + innerProductVector X XA j))}

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Fin n → Fin m → ℝ) (y : Fin n → ℝ)
    (A : Finset (Fin m)) (c : Fin m → ℝ) (C gamma : ℝ) (jHat : Fin m),
  (∑ i, y i = 0) →
  (∀ j, ∑ i, X i j = 0) →
  (∀ j, ∑ i, (X i j) ^ 2 = 1) →
  LinearIndependent ℝ (fun j => fun i => X i j) →
  (∀ j ∈ A, c j = C * Real.sign (c j)) →
  c = currentCorrelations X y 0 →
  C = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨jHat⟩) (fun j => |c j|) →
  (∀ j, j ∈ A ↔ |c j| = C) →
  gamma ∈ joiningCandidates X (signedActiveCovariates X c A) A c C →
  (∀ g ∈ joiningCandidates X (signedActiveCovariates X c A) A c C, gamma ≤ g) →
  jHat ∉ A →
  ((gamma = (C - c jHat) /
      (equiangularScale (signedActiveCovariates X c A) -
        innerProductVector X (signedActiveCovariates X c A) jHat)) ∨
   (gamma = (C + c jHat) /
      (equiangularScale (signedActiveCovariates X c A) +
        innerProductVector X (signedActiveCovariates X c A) jHat))) →
  (∀ j, j ∉ A →
    (c j - gamma * innerProductVector X (signedActiveCovariates X c A) j =
        C - gamma * equiangularScale (signedActiveCovariates X c A) ∨
     -(c j - gamma * innerProductVector X (signedActiveCovariates X c A) j) =
        C - gamma * equiangularScale (signedActiveCovariates X c A)) →
    gamma ≤ (C - c j) /
      (equiangularScale (signedActiveCovariates X c A) -
        innerProductVector X (signedActiveCovariates X c A) j) ∨
    gamma ≤ (C + c j) /
      (equiangularScale (signedActiveCovariates X c A) +
        innerProductVector X (signedActiveCovariates X c A) j)) →
  (C - gamma * equiangularScale (signedActiveCovariates X c A)) =
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨jHat⟩)
      (fun j => |c j - gamma *
        innerProductVector X (signedActiveCovariates X c A) j|)

end Audit.A3271s31
