import Mathlib
import Audit.A4535

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7394

open scoped BigOperators
open Finset
open Audit.A4535

private lemma vnorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ vnorm x := Real.sqrt_nonneg _

private lemma vnorm_sq {d : ℕ} (x : Fin d → ℝ) : vnorm x ^ 2 = ∑ k, x k ^ 2 := by
  rw [vnorm, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))]

private lemma vnorm_eq_zero {d : ℕ} (x : Fin d → ℝ) : vnorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext k
    have h2 : vnorm x ^ 2 = 0 := by rw [h]; ring
    rw [vnorm_sq] at h2
    have hk : x k ^ 2 = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp h2 k (Finset.mem_univ k)
    exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hk
  · intro h; rw [h]; simp [vnorm]

private lemma coord_le_vnorm {d : ℕ} (x : Fin d → ℝ) (k : Fin d) : |x k| ≤ vnorm x := by
  have h1 : x k ^ 2 ≤ ∑ i, x i ^ 2 := Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ k)
  calc |x k| = Real.sqrt (x k ^ 2) := by rw [Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt (∑ i, x i ^ 2) := Real.sqrt_le_sqrt h1
    _ = vnorm x := rfl

private lemma vdot_le {d : ℕ} (x y : Fin d → ℝ) : vdot x y ≤ vnorm x * vnorm y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) x y
  have h' : vdot x y ^ 2 ≤ (vnorm x * vnorm y) ^ 2 := by
    rw [mul_pow, vnorm_sq, vnorm_sq]; exact h
  calc vdot x y ≤ |vdot x y| := le_abs_self _
    _ = Real.sqrt (vdot x y ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((vnorm x * vnorm y) ^ 2) := Real.sqrt_le_sqrt h'
    _ = vnorm x * vnorm y := Real.sqrt_sq (mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _))

private lemma vnorm_neg {d : ℕ} (x : Fin d → ℝ) : vnorm (-x) = vnorm x := by
  simp [vnorm]

private lemma abs_vdot_le {d : ℕ} (x y : Fin d → ℝ) : |vdot x y| ≤ vnorm x * vnorm y := by
  rw [abs_le]
  constructor
  · have h := vdot_le x (-y)
    simp only [vdot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, vnorm_neg] at h
    change -(vnorm x * vnorm y) ≤ ∑ i, x i * y i
    linarith
  · exact vdot_le x y

private lemma frobSq_nonneg {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobSq U :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

private noncomputable def fsqrt {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) : ℝ := Real.sqrt (frobSq U)

private lemma fsqrt_sq {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) : fsqrt U ^ 2 = frobSq U :=
  Real.sq_sqrt (frobSq_nonneg U)

private lemma fsqrt_nonneg {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ fsqrt U :=
  Real.sqrt_nonneg _

private lemma vnorm_mulVec_le {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    vnorm (U.mulVec x) ≤ fsqrt U * vnorm x := by
  have h1 : vnorm (U.mulVec x) ^ 2 ≤ (fsqrt U * vnorm x) ^ 2 := by
    rw [vnorm_sq, mul_pow, fsqrt_sq, vnorm_sq, frobSq, Finset.sum_mul]
    change ∑ i, (∑ j, U i j * x j) ^ 2 ≤ ∑ i, (∑ j, U i j ^ 2) * ∑ k, x k ^ 2
    exact Finset.sum_le_sum (fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  calc vnorm (U.mulVec x) = Real.sqrt (vnorm (U.mulVec x) ^ 2) := (Real.sqrt_sq (vnorm_nonneg _)).symm
    _ ≤ Real.sqrt ((fsqrt U * vnorm x) ^ 2) := Real.sqrt_le_sqrt h1
    _ = fsqrt U * vnorm x := Real.sqrt_sq (mul_nonneg (fsqrt_nonneg _) (vnorm_nonneg _))

private lemma abs_vdot_mulVec_le {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    |vdot x (U.mulVec x)| ≤ fsqrt U * vnorm x ^ 2 := by
  calc |vdot x (U.mulVec x)| ≤ vnorm x * vnorm (U.mulVec x) := abs_vdot_le _ _
    _ ≤ vnorm x * (fsqrt U * vnorm x) := by
        exact mul_le_mul_of_nonneg_left (vnorm_mulVec_le U x) (vnorm_nonneg _)
    _ = fsqrt U * vnorm x ^ 2 := by ring

private lemma vnorm_inv_mulVec_le {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hge : ∀ x : Fin d → ℝ, lam * vnorm x ^ 2 ≤ vdot x (H.mulVec x))
    (hHinv : H * H⁻¹ = 1) (y : Fin d → ℝ) :
    vnorm (H⁻¹.mulVec y) ≤ vnorm y / lam := by
  have key : lam * vnorm (H⁻¹.mulVec y) ^ 2 ≤ vnorm (H⁻¹.mulVec y) * vnorm y := by
    calc lam * vnorm (H⁻¹.mulVec y) ^ 2
        ≤ vdot (H⁻¹.mulVec y) (H.mulVec (H⁻¹.mulVec y)) := hge _
      _ = vdot (H⁻¹.mulVec y) y := by rw [Matrix.mulVec_mulVec, hHinv, Matrix.one_mulVec]
      _ ≤ vnorm (H⁻¹.mulVec y) * vnorm y := vdot_le _ _
  rcases eq_or_lt_of_le (vnorm_nonneg (H⁻¹.mulVec y)) with h | h
  · rw [← h]; exact div_nonneg (vnorm_nonneg y) hlam.le
  · have hk : (lam * vnorm (H⁻¹.mulVec y)) * vnorm (H⁻¹.mulVec y) ≤ vnorm y * vnorm (H⁻¹.mulVec y) := by
      nlinarith [key]
    have h2 : lam * vnorm (H⁻¹.mulVec y) ≤ vnorm y := le_of_mul_le_mul_right hk h
    rw [le_div_iff₀ hlam]; linarith

private lemma quadForm_add_le {d : ℕ} {H U : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hge : ∀ x : Fin d → ℝ, lam * vnorm x ^ 2 ≤ vdot x (H.mulVec x))
    (hU : fsqrt U ≤ lam / 2) (z : Fin d → ℝ) :
    (lam / 2) * vnorm z ^ 2 ≤ vdot z ((U + H).mulVec z) := by
  have h1 := hge z
  have h2 := abs_vdot_mulVec_le U z
  rw [abs_le] at h2
  rw [Matrix.add_mulVec]
  have hsum : vdot z (U.mulVec z + H.mulVec z) = vdot z (U.mulVec z) + vdot z (H.mulVec z) := by
    simp [vdot, mul_add, Finset.sum_add_distrib]
  rw [hsum]
  nlinarith [h1, h2.1, h2.2]

private lemma isUnit_det_add {d : ℕ} {H U : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hge : ∀ x : Fin d → ℝ, lam * vnorm x ^ 2 ≤ vdot x (H.mulVec x))
    (hU : fsqrt U ≤ lam / 2) : IsUnit (U + H).det := by
  have hinj : Function.Injective (U + H).mulVec := by
    intro x y hxy
    have hsub : (U + H).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hz := quadForm_add_le hge hU (x - y)
    rw [hsub] at hz
    simp only [vdot, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hz
    have hv : vnorm (x - y) = 0 := by
      by_contra hne
      have hpos : 0 < vnorm (x - y) := lt_of_le_of_ne (vnorm_nonneg _) (Ne.symm hne)
      have h2 : 0 < lam / 2 := by linarith
      have h3 := mul_pos h2 hpos
      nlinarith [hz, h3, hpos]
    have h0 : x - y = 0 := (vnorm_eq_zero _).mp hv
    exact sub_eq_zero.mp h0
  have hunit : IsUnit (U + H) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact (Matrix.isUnit_iff_isUnit_det (U + H)).mp hunit

private lemma vnorm_inv_add_mulVec_le {d : ℕ} {H U : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hge : ∀ x : Fin d → ℝ, lam * vnorm x ^ 2 ≤ vdot x (H.mulVec x))
    (hU : fsqrt U ≤ lam / 2) (hB : (U + H) * (U + H)⁻¹ = 1) (y : Fin d → ℝ) :
    vnorm ((U + H)⁻¹.mulVec y) ≤ 2 * vnorm y / lam := by
  have key : (lam / 2) * vnorm ((U + H)⁻¹.mulVec y) ^ 2 ≤ vnorm ((U + H)⁻¹.mulVec y) * vnorm y := by
    calc (lam / 2) * vnorm ((U + H)⁻¹.mulVec y) ^ 2
        ≤ vdot ((U + H)⁻¹.mulVec y) ((U + H).mulVec ((U + H)⁻¹.mulVec y)) := quadForm_add_le hge hU _
      _ = vdot ((U + H)⁻¹.mulVec y) y := by rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
      _ ≤ vnorm ((U + H)⁻¹.mulVec y) * vnorm y := vdot_le _ _
  rcases eq_or_lt_of_le (vnorm_nonneg ((U + H)⁻¹.mulVec y)) with h | h
  · rw [← h]; exact div_nonneg (mul_nonneg (by norm_num) (vnorm_nonneg y)) hlam.le
  · have hk : (lam / 2 * vnorm ((U + H)⁻¹.mulVec y)) * vnorm ((U + H)⁻¹.mulVec y) ≤
        vnorm y * vnorm ((U + H)⁻¹.mulVec y) := by nlinarith [key]
    have h2 : lam / 2 * vnorm ((U + H)⁻¹.mulVec y) ≤ vnorm y := le_of_mul_le_mul_right hk h
    rw [le_div_iff₀ hlam]; linarith

private noncomputable def ellLin {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ) (k : Fin d) :
    (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ where
  toFun uv := (H⁻¹.mulVec (uv.1.mulVec (H⁻¹.mulVec p))) k - (H⁻¹.mulVec uv.2) k
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, Matrix.add_mulVec, Pi.add_apply]
    ring
  map_smul' c a := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

theorem prove_claim_9 : Audit.A4535.claim_9 := by
  intro d H p lam k hlam hsym hge hunit
  have hHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hunit
  have hHinv' : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hunit
  refine ⟨ellLin H p k, fun U v => rfl, ?_⟩
  intro U v hUV
  have hU : fsqrt U ≤ lam / 2 := by
    rw [fsqrt]
    have h1 : frobSq U ≤ (lam / 2) ^ 2 := by
      have h2 : frobSq U ≤ frobSq U + vnorm v ^ 2 := le_add_of_nonneg_right (by positivity)
      have h3 : (lam / 2) ^ 2 = lam ^ 2 / 4 := by ring
      linarith
    calc Real.sqrt (frobSq U) ≤ Real.sqrt ((lam / 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = lam / 2 := Real.sqrt_sq (by linarith)
  have hdet : IsUnit (U + H).det := isUnit_det_add hlam hge hU
  have hB : (U + H) * (U + H)⁻¹ = 1 := Matrix.mul_nonsing_inv (U + H) hdet
  have hHB : H * (U + H)⁻¹ = 1 - U * (U + H)⁻¹ := by
    rw [Matrix.add_mul] at hB
    rw [← hB, add_comm]
    abel
  have hBeq : (U + H)⁻¹ = H⁻¹ - H⁻¹ * U * (U + H)⁻¹ := by
    have h := congrArg (fun M => H⁻¹ * M) hHB
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hHinv', Matrix.one_mul] at h
    rw [← Matrix.mul_assoc] at h
    exact h
  have hAB : H⁻¹ - (U + H)⁻¹ = H⁻¹ * U * (U + H)⁻¹ := by
    conv_lhs => rw [hBeq]
    abel
  have hmat : U * (H⁻¹ - (U + H)⁻¹) = U * H⁻¹ * U * (U + H)⁻¹ := by
    rw [hAB]; noncomm_ring
  have e1 : (H⁻¹.mulVec p) k - ((U + H)⁻¹.mulVec p) k =
      (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec p))) k := by
    rw [← Pi.sub_apply, ← Matrix.sub_mulVec, hAB]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have e2 : (H⁻¹.mulVec v) k - ((U + H)⁻¹.mulVec v) k =
      (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec v))) k := by
    rw [← Pi.sub_apply, ← Matrix.sub_mulVec, hAB]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have e3 : (H⁻¹.mulVec (U.mulVec (H⁻¹.mulVec p))) k -
      (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec p))) k =
      (H⁻¹.mulVec (U.mulVec (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec p))))) k := by
    have e3v : H⁻¹.mulVec (U.mulVec (H⁻¹.mulVec p)) - H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec p)) =
        H⁻¹.mulVec (U.mulVec (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec p)))) := by
      rw [← Matrix.mulVec_sub, ← Matrix.mulVec_sub, ← Matrix.sub_mulVec]
      have step : U.mulVec ((H⁻¹ - (U + H)⁻¹).mulVec p) =
          (U * (H⁻¹ - (U + H)⁻¹)).mulVec p := Matrix.mulVec_mulVec ..
      rw [step, hmat]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrFun e3v k
  have hkey : psiCoord H p k U v - ellCoord H p k U v =
      (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec v))) k -
        (H⁻¹.mulVec (U.mulVec (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec p))))) k := by
    simp only [psiCoord, ellCoord]
    rw [Matrix.mulVec_add, Pi.add_apply]
    linear_combination e1 + e2 - e3
  have hA : ∀ y : Fin d → ℝ, vnorm (H⁻¹.mulVec y) ≤ vnorm y / lam := vnorm_inv_mulVec_le hlam hge hHinv
  have hBnd : ∀ y : Fin d → ℝ, vnorm ((U + H)⁻¹.mulVec y) ≤ 2 * vnorm y / lam :=
    vnorm_inv_add_mulVec_le hlam hge hU hB
  have ht1 : |(H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec v))) k| ≤ 2 * fsqrt U * vnorm v / lam ^ 2 := by
    have h := coord_le_vnorm (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec v))) k
    have h2 : vnorm (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec v))) ≤ 2 * fsqrt U * vnorm v / lam ^ 2 := by
      calc vnorm (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec v)))
          ≤ vnorm (U.mulVec ((U + H)⁻¹.mulVec v)) / lam := hA _
        _ ≤ (fsqrt U * vnorm ((U + H)⁻¹.mulVec v)) / lam :=
            div_le_div_of_nonneg_right (vnorm_mulVec_le U _) hlam.le
        _ ≤ (fsqrt U * (2 * vnorm v / lam)) / lam :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hBnd v) (fsqrt_nonneg U)) hlam.le
        _ = 2 * fsqrt U * vnorm v / lam ^ 2 := by field_simp
    linarith
  have ht2 : |(H⁻¹.mulVec (U.mulVec (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec p))))) k| ≤
      2 * fsqrt U ^ 2 * vnorm p / lam ^ 3 := by
    have h := coord_le_vnorm (H⁻¹.mulVec (U.mulVec (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec p))))) k
    have h2 : vnorm (H⁻¹.mulVec (U.mulVec (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec p))))) ≤
        2 * fsqrt U ^ 2 * vnorm p / lam ^ 3 := by
      calc vnorm (H⁻¹.mulVec (U.mulVec (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec p)))))
          ≤ vnorm (U.mulVec (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec p)))) / lam := hA _
        _ ≤ (fsqrt U * vnorm (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec p)))) / lam :=
            div_le_div_of_nonneg_right (vnorm_mulVec_le U _) hlam.le
        _ ≤ (fsqrt U * (vnorm (U.mulVec ((U + H)⁻¹.mulVec p)) / lam)) / lam :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hA _) (fsqrt_nonneg U)) hlam.le
        _ ≤ (fsqrt U * ((fsqrt U * vnorm ((U + H)⁻¹.mulVec p)) / lam)) / lam :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (vnorm_mulVec_le U _) hlam.le)
                (fsqrt_nonneg U)) hlam.le
        _ ≤ (fsqrt U * ((fsqrt U * (2 * vnorm p / lam)) / lam)) / lam :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hBnd p) (fsqrt_nonneg U)) hlam.le)
                (fsqrt_nonneg U)) hlam.le
        _ = 2 * fsqrt U ^ 2 * vnorm p / lam ^ 3 := by field_simp
    linarith
  have hmain : |psiCoord H p k U v - ellCoord H p k U v| ≤
      2 * fsqrt U * vnorm v / lam ^ 2 + 2 * fsqrt U ^ 2 * vnorm p / lam ^ 3 := by
    rw [hkey]
    have htri : |(H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec v))) k -
        (H⁻¹.mulVec (U.mulVec (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec p))))) k| ≤
        |(H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec v))) k| +
        |(H⁻¹.mulVec (U.mulVec (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec p))))) k| := by
      have := abs_add_le ((H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec v))) k)
        (-(H⁻¹.mulVec (U.mulVec (H⁻¹.mulVec (U.mulVec ((U + H)⁻¹.mulVec p))))) k)
      simpa [sub_eq_add_neg] using this
    linarith [ht1, ht2]
  have hfin : 2 * fsqrt U * vnorm v / lam ^ 2 + 2 * fsqrt U ^ 2 * vnorm p / lam ^ 3 ≤
      ((lam + 2 * vnorm p) / lam ^ 3) * (frobSq U + vnorm v ^ 2) := by
    have h1 : 2 * fsqrt U * vnorm v ≤ fsqrt U ^ 2 + vnorm v ^ 2 := by
      nlinarith [sq_nonneg (fsqrt U - vnorm v)]
    have h2 : fsqrt U ^ 2 = frobSq U := fsqrt_sq U
    have hlam3 : 0 < lam ^ 3 := by positivity
    have hr : 0 ≤ vnorm p := vnorm_nonneg p
    have hq : 0 ≤ vnorm v := vnorm_nonneg v
    have hs : 0 ≤ fsqrt U := fsqrt_nonneg U
    have hstep : 2 * fsqrt U * vnorm v * lam + 2 * fsqrt U ^ 2 * vnorm p ≤
        (fsqrt U ^ 2 + vnorm v ^ 2) * lam + 2 * frobSq U * vnorm p := by
      have h3 := mul_le_mul_of_nonneg_right h1 hlam.le
      nlinarith [h3, h2]
    have hlast : (fsqrt U ^ 2 + vnorm v ^ 2) * lam + 2 * frobSq U * vnorm p ≤
        (lam + 2 * vnorm p) * (frobSq U + vnorm v ^ 2) := by
      have h4 : 0 ≤ 2 * vnorm p * vnorm v ^ 2 := by positivity
      have h5 : lam * fsqrt U ^ 2 = lam * frobSq U := by rw [h2]
      nlinarith [h5, h4]
    have hfin' : 2 * fsqrt U * vnorm v * lam + 2 * fsqrt U ^ 2 * vnorm p ≤
        (lam + 2 * vnorm p) * (frobSq U + vnorm v ^ 2) := le_trans hstep hlast
    have e1 : 2 * fsqrt U * vnorm v / lam ^ 2 + 2 * fsqrt U ^ 2 * vnorm p / lam ^ 3 =
        (2 * fsqrt U * vnorm v * lam + 2 * fsqrt U ^ 2 * vnorm p) / lam ^ 3 := by field_simp
    have e2 : ((lam + 2 * vnorm p) / lam ^ 3) * (frobSq U + vnorm v ^ 2) =
        ((lam + 2 * vnorm p) * (frobSq U + vnorm v ^ 2)) / lam ^ 3 := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hfin' hlam3.le
  exact hmain.trans hfin

end Sub.S7394
