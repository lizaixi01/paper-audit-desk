import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3458s5

structure FusionCategoryData (n : ℕ) where
  fusionCoeff : Fin n → Fin n → Fin n → ℕ
  dualLabel : Fin n → Fin n
  zeroLabel : Fin n
  fpDimOfFusionMatrix : Fin n → ℝ
  dual_involutive : ∀ i : Fin n, dualLabel (dualLabel i) = i
  dual_zeroLabel : dualLabel zeroLabel = zeroLabel
  unit_left : ∀ i j : Fin n,
    fusionCoeff zeroLabel i j = if j = i then 1 else 0
  unit_right : ∀ i j : Fin n,
    fusionCoeff i zeroLabel j = if j = i then 1 else 0
  zero_coeff : ∀ i j : Fin n,
    fusionCoeff i j zeroLabel = if i = dualLabel j then 1 else 0
  assoc_coeff : ∀ i j k l : Fin n,
    (∑ m : Fin n, fusionCoeff i j m * fusionCoeff m k l) =
      ∑ m : Fin n, fusionCoeff j k m * fusionCoeff i m l
  fpDim_pos : ∀ i : Fin n, 0 < fpDimOfFusionMatrix i
  fpDim_zero : fpDimOfFusionMatrix zeroLabel = 1
  fpDim_dual : ∀ i : Fin n,
    fpDimOfFusionMatrix (dualLabel i) = fpDimOfFusionMatrix i
  fpDim_hom : ∀ i j : Fin n,
    fpDimOfFusionMatrix i * fpDimOfFusionMatrix j =
      ∑ k : Fin n, (fusionCoeff i j k : ℝ) * fpDimOfFusionMatrix k
  fpDim_is_eigenvalue : ∀ a k : Fin n,
    (∑ j : Fin n, (fusionCoeff a j k : ℝ) * fpDimOfFusionMatrix j) =
      fpDimOfFusionMatrix a * fpDimOfFusionMatrix k
  fpDim_is_largest_real_eigenvalue : ∀ (a : Fin n) (x : ℝ)
    (v : Fin n → ℝ), v ≠ 0 →
    (∀ k : Fin n,
      (∑ j : Fin n, (fusionCoeff a j k : ℝ) * v j) = x * v k) →
    x ≤ fpDimOfFusionMatrix a

def fusionMatrix {n : ℕ} (C : FusionCategoryData n) (a : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j => (C.fusionCoeff a j k : ℝ)

def fpDim {n : ℕ} (C : FusionCategoryData n) (a : Fin n) : ℝ :=
  C.fpDimOfFusionMatrix a

def maxNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : (Finset.univ.product Finset.univ).Nonempty then
    (Finset.univ.product Finset.univ).sup' h (fun p => |A p.1 p.2|)
  else
    0

def claim_1 : Prop :=
  ∀ (n : ℕ) (C : FusionCategoryData n), 0 < n →
    ∀ a : Fin n,
      maxNorm (fusionMatrix C a) ≤ fpDim C a ∧
        fpDim C a ≤ (n : ℝ) * maxNorm (fusionMatrix C a)

end Audit.A3458s5
