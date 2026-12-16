import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s91

noncomputable def paperDot {n : ℕ} (v w : Fin n → ℝ) : ℝ :=
  ∑ i, v i * w i

noncomputable def paperSignedCol {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (s : Fin m → ℝ) (j : Fin m) : Fin n → ℝ :=
  fun i => s j * X i j

noncomputable def paperGram {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (s : Fin m → ℝ) (A : Finset (Fin m)) : Matrix A A ℝ :=
  fun i j => paperDot (paperSignedCol X s i) (paperSignedCol X s j)

noncomputable def paperOnes {m : ℕ} (A : Finset (Fin m)) : A → ℝ :=
  fun _ => 1

noncomputable def paperGramInvOnes {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (s : Fin m → ℝ) (A : Finset (Fin m)) : A → ℝ :=
  (paperGram X s A)⁻¹.mulVec (paperOnes A)

noncomputable def paperA {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (s : Fin m → ℝ) (A : Finset (Fin m)) : ℝ :=
  Real.sqrt ((∑ j : A, paperGramInvOnes X s A j)⁻¹)

noncomputable def paperW {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (s : Fin m → ℝ) (A : Finset (Fin m)) : A → ℝ :=
  fun j => paperA X s A * paperGramInvOnes X s A j

noncomputable def paperU {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (s : Fin m → ℝ) (A : Finset (Fin m)) : Fin n → ℝ :=
  fun i => ∑ j : A, paperW X s A j * paperSignedCol X s j i

noncomputable def paperCorr {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y mu : Fin n → ℝ) (j : Fin m) : ℝ :=
  paperDot (fun i => X i j) (fun i => y i - mu i)

noncomputable def paperChat {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y mu : Fin n → ℝ) : ℝ :=
  ⨆ j : Fin m, |paperCorr X y mu j|

noncomputable def paperMaxSet {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y mu : Fin n → ℝ) : Finset (Fin m) :=
  @Finset.filter (Fin m)
    (fun j => |paperCorr X y mu j| = paperChat X y mu)
    (fun j => Classical.propDecidable _) Finset.univ

noncomputable def paperCLars {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y mu : Fin n → ℝ) (s : Fin m → ℝ) (A : Finset (Fin m)) : ℝ → ℝ :=
  fun γ => paperChat X y (fun i => mu i + γ * paperU X s A i)

noncomputable def paperCStage {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y mu : Fin n → ℝ) (s : Fin m → ℝ) (B : Finset (Fin m)) : ℝ → ℝ :=
  fun γ => paperChat X y (fun i => mu i + γ * paperU X s B i)

noncomputable def paperFaceOk {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (s : Fin m → ℝ) (A B : Finset (Fin m)) : Prop :=
  B ⊆ A ∧ B.Nonempty ∧
    (∀ j : B, 0 < paperGramInvOnes X s B j) ∧
    (∀ j ∈ A, j ∉ B →
      paperA X s B * paperDot (paperSignedCol X s j) (paperU X s B) ≥
        paperA X s B * paperA X s B) ∧
    (∀ j ∈ A, j ∉ B →
      paperA X s B * paperDot (paperSignedCol X s j) (paperU X s B) ≠
        paperA X s B * paperA X s B)

noncomputable def paperBhat {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y mu : Fin n → ℝ) (s : Fin m → ℝ) : Finset (Fin m) :=
  @Finset.filter (Fin m)
    (fun j => ∃ B : Finset (Fin m), j ∈ B ∧
      paperFaceOk X s (paperMaxSet X y mu) B)
    (fun j => Classical.propDecidable _) Finset.univ

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y mu : Fin n → ℝ)
    (s : Fin m → ℝ),
    (∑ i, y i) = 0 →
    (∀ j : Fin m, (∑ i, X i j) = 0) →
    (∀ j : Fin m, (∑ i, X i j * X i j) = 1) →
    LinearIndependent ℝ (fun j : Fin m => (fun i => X i j)) →
    (∀ j : Fin m, s j = Real.sign (paperCorr X y mu j)) →
    let A := paperMaxSet X y mu
    let B := paperBhat X y mu s
    A.Nonempty →
    B.Nonempty →
    paperFaceOk X s A B →
    (∀ u : Fin n → ℝ, (∑ i, u i * u i) = 1 →
      ∀ i : B, paperDot (paperSignedCol X s i) u = paperA X s B →
      paperDot (fun i => mu i) (fun _ => (0 : ℝ)) = 0 →
      (⨅ j : A, |paperDot (paperSignedCol X s j) u|) ≤ paperA X s B) →
    HasDerivAt (paperCLars X y mu s A) (-paperA X s A) 0 →
    HasDerivAt (paperCStage X y mu s B) (-paperA X s B) 0 →
    deriv (paperCLars X y mu s A) 0 / deriv (paperCStage X y mu s B) 0 =
      paperA X s A / paperA X s B

end Audit.A3271s91
