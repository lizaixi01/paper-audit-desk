import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7563

open Real Filter Topology Matrix

noncomputable def lap {n : ℕ} (c : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = j then ((∑ k ∈ Finset.univ.erase i, c i k : ℝ) : ℂ)
    else -(c i j : ℂ)

noncomputable def injection {n : ℕ} (a b i : Fin n) : ℂ :=
  (if i = a then 1 else 0) - (if i = b then 1 else 0)

-- Unit current enters a and leaves b. Real voltages give the same drop in every gauge.
def claim_1 : Prop :=
  ∀ (n : ℕ) (c : Fin n → Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℝ) (z : Fin n),
    (∀ i j, c i j = c j i ∧ 0 ≤ c i j) →
    Uᴴ * U = 1 → U * Uᴴ = 1 →
    lap c = U * Matrix.diagonal (fun j => (d j : ℂ)) * Uᴴ →
    d z = 0 → (∀ j, j ≠ z → d j ≠ 0) →
    (∀ i, U i z = (1 : ℂ) / (Real.sqrt (n : ℝ) : ℂ)) →
    ∀ a b : Fin n,
      (∃ V : Fin n → ℝ, (lap c).mulVec (fun i => (V i : ℂ)) = injection a b) ∧
      ∀ V : Fin n → ℝ, (lap c).mulVec (fun i => (V i : ℂ)) = injection a b →
        V a - V b = ∑ j ∈ Finset.univ.erase z, Complex.normSq (U a j - U b j) / d j

noncomputable def latticeSum (N : ℕ) (α : ℝ) (l : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range N,
    Real.cos (l * (α * (j : ℝ) * π / N)) / (Real.cosh x - Real.cos (α * (j : ℝ) * π / N))) / N

noncomputable def rhsOne (N l : ℕ) (x : ℝ) : ℝ :=
  Real.cosh (((N : ℝ) - l) * x) / (Real.sinh x * Real.sinh (N*x)) +
  (1 / Real.sinh x ^ 2 + (1 - (-1:ℝ)^l) / (4 * Real.cosh (x/2)^2)) / N

noncomputable def rhsTwo (N l : ℕ) (x : ℝ) : ℝ :=
  Real.cosh (((N : ℝ)/2 - l) * x) / (Real.sinh x * Real.sinh (N*x/2))

-- At zero both expressions have a pole. Use their limits from positive x.
def agreesAtPositiveAndPole (f g : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → f x = g x) ∧ Tendsto f (𝓝[>] 0) atTop ∧ Tendsto g (𝓝[>] 0) atTop

def claim_2 : Prop :=
  ∀ N : ℕ, 0 < N →
    (∀ l : ℕ, l < 2*N → agreesAtPositiveAndPole (latticeSum N 1 l) (rhsOne N l)) ∧
    (∀ l : ℕ, l < N → agreesAtPositiveAndPole (latticeSum N 2 l) (rhsTwo N l))

def claim_3 : Prop :=
  ∀ (N : ℕ) (x : ℝ), 0 < N → 0 ≤ x →
    (∏ j ∈ Finset.range N, (Real.cosh x - Real.cos ((j:ℝ)*π/N))) =
      Real.sinh (N*x) * Real.tanh (x/2)

def claim_4 : Prop :=
  ∀ (N : ℕ) (x : ℝ), 0 < N → 0 ≤ x →
    (∏ j ∈ Finset.range N, (Real.cosh x - Real.cos (2*(j:ℝ)*π/N))) =
      Real.sinh (N*x/2)^2

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have a := h 2 (2 * Real.log 2) (by decide) (by have := Real.log_pos (show (1:ℝ) < 2 by norm_num); positivity)
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero] at a
  have ex : Real.exp (2 * Real.log 2) = 4 := by
    rw [two_mul,Real.exp_add, Real.exp_log (by norm_num)]; norm_num
  have ex' : Real.exp (2 * (2 * Real.log 2)) = 16 := by
    rw [two_mul, Real.exp_add, ex];norm_num
  norm_num [Real.tanh_eq, Real.cosh_eq,Real.sinh_eq, Real.exp_neg, ex, ex',
    Real.exp_log (by norm_num : (0:ℝ) < 2)] at a

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  have a := h 4 (Real.log 2) (by decide) (Real.log_pos (by norm_num)).le
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,Nat.cast_zero,Nat.cast_succ,
    Nat.cast_ofNat] at a
  have ex : Real.exp (2 * Real.log 2) = 4 := by
    rw [two_mul, Real.exp_add, Real.exp_log (by norm_num)];norm_num
  have three : Real.cos (3*π/2) = 0 := by
    rw [show 3*π/2=π/2+π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  norm_num [show 2*π/4=π/2 by ring, show 6*π/4=3*π/2 by ring, show 4*π/4=π by ring, Real.cosh_eq, Real.sinh_eq, Real.exp_neg, ex, three,
    show 4*Real.log 2/2=2*Real.log 2 by ring,
    Real.exp_log (by norm_num : (0:ℝ)<2)] at a

theorem transform_source {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (a b j : Fin n) :
    (Uᴴ.mulVec (injection a b)) j = star (U a j - U b j) := by
  simp [Matrix.mulVec,dotProduct,injection,mul_sub,Finset.sum_sub_distrib,star_sub]

theorem diag_calc {n : ℕ} (d v : Fin n → ℂ) (j : Fin n) :
    ((Matrix.diagonal d).mulVec v) j = d j * v j := by
  simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply]

theorem real_voltage {n : ℕ} (c : Fin n → Fin n → ℝ) (a b : Fin n)
    {v : Fin n → ℂ} (hv : (lap c).mulVec v = injection a b) :
    (lap c).mulVec (fun i => ((v i).re : ℂ)) = injection a b := by
  funext j
  have hRe : ∀ i k, ((lap c) i k).im = 0 := by
    intro i k
    simp only [lap,Matrix.of_apply]
    split <;> simp
  have hIm : (injection a b j).im = 0 := by
    unfold injection
    split_ifs <;> simp
  have e := congrArg Complex.re (congrFun hv j)
  simp only [Matrix.mulVec,dotProduct,Complex.re_sum,Complex.mul_re,hRe,zero_mul,sub_zero] at e
  apply Complex.ext
  · simp only [Matrix.mulVec,dotProduct,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    exact e
  · simp [Matrix.mulVec,dotProduct,Complex.im_sum,Complex.mul_im,hRe,hIm]

theorem prove_claim_1 : claim_1 := by
  intro n c U d z _ left right spec dz nonzero constant a b
  let D := Matrix.diagonal (fun j => (d j : ℂ))
  let u := Uᴴ.mulVec (injection a b)
  have uz : u z = 0 := by
    simp [u,transform_source,constant]
  constructor
  · let y := fun i => u i / (d i : ℂ)
    have hy : D.mulVec y = u := by
      funext i
      unfold D
      rw [diag_calc]
      by_cases he : i = z
      · subst i; simp [dz,uz]
      · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (nonzero _ he))
    have sol : (lap c).mulVec (U.mulVec y) = injection a b := by
      rw [spec]
      change ((U * D * Uᴴ).mulVec (U.mulVec y)) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, left, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hy]
      unfold u
      rw [Matrix.mulVec_mulVec,right,Matrix.one_mulVec]
    exact ⟨_,real_voltage c a b sol⟩
  · intro V hv
    let v := fun i => (V i : ℂ)
    let y := Uᴴ.mulVec v
    have recon : U.mulVec y = v := by
      unfold y
      rw [Matrix.mulVec_mulVec,right,Matrix.one_mulVec]
    have hy : D.mulVec y = u := by
      unfold u
      rw [← hv,spec]
      change D.mulVec y = Uᴴ.mulVec ((U * D * Uᴴ).mulVec v)
      rw [Matrix.mulVec_mulVec v Uᴴ (U * D * Uᴴ), ← Matrix.mul_assoc, ← Matrix.mul_assoc, left,Matrix.one_mul,
        ← Matrix.mulVec_mulVec]
      <;> rfl
    have coord (i : Fin n) (hi : i ≠ z) : y i = star (U a i - U b i) / (d i : ℂ) := by
      have e := congrFun hy i
      change ((Matrix.diagonal (fun j => (d j : ℂ))).mulVec y) i =
        (Uᴴ.mulVec (injection a b)) i at e
      rw [diag_calc,transform_source] at e
      exact (eq_div_iff (Complex.ofReal_ne_zero.mpr (nonzero _ hi))).mpr
        ((mul_comm _ _).trans e)
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sub,Complex.ofReal_sum]
    change v a - v b = _
    calc
      _ = (U.mulVec y) a - (U.mulVec y) b := by rw [recon]
      _ = ∑ i, (U a i - U b i) * y i := by
        simp only [Matrix.mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib]
      _ = ∑ i ∈ Finset.univ.erase z, (U a i - U b i) * y i := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ z)]
        simp [constant]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [coord i (Finset.mem_erase.mp hi).1, ← mul_div_assoc,
          Complex.star_def,Complex.mul_conj, Complex.ofReal_div]

end Audit.A7563
