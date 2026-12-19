import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7520

open Matrix
open scoped Matrix

abbrev SqC (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def unitQ {n : ℕ} (U : SqC n) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1

def spectralData {n : ℕ} (A U : SqC n) (d : Fin n → ℝ) : Prop :=
  unitQ U ∧ Monotone d ∧ A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ

def claim_1 : Prop :=
  ∀ (n : ℕ) (A U : SqC (n+1)) (d : Fin (n+1) → ℝ),
    A.IsHermitian → spectralData A U d →
    ∀ (i j : Fin (n+1)) (W : SqC n) (μ : Fin n → ℝ),
      spectralData (A.submatrix j.succAbove j.succAbove) W μ →
      (Complex.normSq (U j i) : ℂ) *
        (∏ k ∈ Finset.univ.erase i, ((d i : ℂ) - (d k : ℂ))) =
        ∏ k, ((d i : ℂ) - (μ k : ℂ))

-- Column zero is the chosen unit vector and the other columns frame its orthogonal complement.
noncomputable def restrictionDet {n : ℕ} (T V : SqC (n+1)) : ℂ :=
  ((Vᴴ * T * V).submatrix Fin.succ Fin.succ).det

def claim_2 : Prop :=
  ∀ (n : ℕ) (T V F : SqC (n+1)),
    T.IsHermitian → unitQ V → unitQ F → (∀ i, (T * V) i 0 = 0) →
    (Complex.normSq ((Vᴴ * F) 0 0) : ℂ) * restrictionDet T V = restrictionDet T F

noncomputable def appendEigen {n : ℕ} (B : Matrix (Fin (n+1)) (Fin n) ℂ)
    (v : Fin (n+1) → ℂ) : SqC (n+1) :=
  Matrix.of (fun r j => Fin.lastCases (motive := fun _ => ℂ) (v r) (fun c => B r c) j)

def claim_3 : Prop :=
  ∀ (n : ℕ) (A U : SqC (n+1)) (d : Fin (n+1) → ℝ) (i : Fin (n+1)),
    A.IsHermitian → spectralData A U d → d i = 0 →
    ∀ B : Matrix (Fin (n+1)) (Fin n) ℂ,
      (Bᴴ * A * B).det =
        (-1 : ℂ)^n * (Polynomial.derivative A.charpoly).eval 0 *
          (Complex.normSq (appendEigen B (fun r => U r i)).det : ℂ)

-- The printed summand in equation (23) does not contain the summation index.
def claim_4 : Prop :=
  ∀ (n : ℕ) (A : SqC (n+1)) (v : Fin (n+1) → ℂ) (r : ℝ),
    A.IsHermitian → (∑ j, Complex.normSq (v j)) = 1 →
    A.mulVec v = (r : ℂ) • v →
    let M := A.submatrix Fin.succ Fin.succ
    let X := fun i : Fin n => A i.succ 0
    let R := (r : ℂ) • (1 : SqC n) - M
    R.det ≠ 0 →
    (Complex.normSq (v 0) : ℂ) =
      1 / (1 + ∑ _j : Fin n, dotProduct (fun i => star (X i)) ((R⁻¹ ^ 2).mulVec X))

noncomputable def keptMinor {n m : ℕ} (A : SqC n) (J K : Finset (Fin n))
    (hj : J.card = m) (hk : K.card = m) : ℂ :=
  (A.submatrix (J.orderEmbOfFin hj) (K.orderEmbOfFin hk)).det

noncomputable def shiftedProduct {n : ℕ} (A : SqC n) (d : Fin n → ℂ)
    (I : Finset (Fin n)) : SqC n :=
  ((I.sort (· ≤ ·)).map (fun i => A - d i • (1 : SqC n))).prod

def claim_5 : Prop :=
  ∀ (n m : ℕ) (A U : SqC n) (d : Fin n → ℂ),
    1 ≤ m → m < n → unitQ U → A = U * Matrix.diagonal d * Uᴴ →
    ∀ (I J K : Finset (Fin n)) (hi : I.card = m) (hj : J.card = m) (hk : K.card = m),
      star (keptMinor U J I hj hi) * keptMinor U K I hk hi *
        (∏ i ∈ I, ∏ j ∈ Iᶜ, (d j - d i)) =
      keptMinor (m := n - m) (shiftedProduct A d I) Jᶜ Kᶜ
        (by rw [Finset.card_compl, Fintype.card_fin, hj])
        (by rw [Finset.card_compl, Fintype.card_fin, hk])

theorem refute_claim_4 : ¬ claim_4 := by
  let A : SqC 3 := !![16, -12, 0; -12, 9, 0; 0, 0, 1]
  let v : Fin 3 → ℂ := ![3/5, 4/5, 0]
  have ha : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.conjTranspose_apply]
  have hv : (∑ j, Complex.normSq (v j)) = 1 := by
    norm_num [v, Fin.sum_univ_succ, Complex.normSq_div, Complex.normSq_ofNat]
  have he : A.mulVec v = ((0 : ℝ) : ℂ) • v := by
    ext i
    fin_cases i <;> norm_num [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  let R : SqC 2 := !![-9,0;0,-1]
  have hr : ((0 : ℝ) : ℂ) • (1 : SqC 2) - A.submatrix Fin.succ Fin.succ = R := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,R, Matrix.submatrix_apply]
  have hd : R.det ≠ 0 := by norm_num [R, Matrix.det_fin_two]
  have hinv : R⁻¹ = !![-1/9,0;0,-1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [R, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  intro h
  have q := h 2 A v 0 ha hv he
  dsimp only at q
  rw [hr] at q
  have e := q hd
  rw [hinv] at e
  norm_num [v, A, Fin.sum_univ_succ, Complex.normSq_div, Complex.normSq_ofNat,
    Matrix.mulVec, Matrix.mul_apply, dotProduct, pow_two, Complex.conj_ofNat] at e

theorem refute_claim_5 : ¬ claim_5 := by
  let U : SqC 2 := !![3/5,4/5; -4/5,3/5]
  let d : Fin 2 → ℂ := ![0,1]
  have hu : unitQ U := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [U, Complex.conj_ofNat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have comp0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have comp1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  intro h
  have e := h 2 1 _ U d (by decide) (by decide) hu rfl {0} {0} {1}
    (Finset.card_singleton _) (Finset.card_singleton _) (Finset.card_singleton _)
  simp only [comp0,comp1, shiftedProduct, Finset.sort_singleton, List.map_singleton,
    List.prod_singleton, Finset.prod_singleton] at e
  change star (keptMinor U {0} {0} _ _) * keptMinor U {1} {0} _ _ * (d 1 - d 0) =
    keptMinor (m := 1) (U * Matrix.diagonal d * Uᴴ - d 0 • 1) {1} {0} _ _ at e
  simp only [keptMinor, Matrix.det_fin_one, Matrix.submatrix_apply, Finset.orderEmbOfFin_singleton] at e
  norm_num [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ,
    U, d, Complex.conj_ofNat, Matrix.vecMul, dotProduct] at e

end Audit.A7520
