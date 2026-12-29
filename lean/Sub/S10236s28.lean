import Mathlib
import Audit.A10236
import Audit.A10236s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s28

open Audit.A10236 Audit.A10236s28 Matrix

variable {n : ℕ}

private theorem form28 (x : Col n) {b : ℝ} (hb : 0 < b) :
    sd x b = sampleScale x / Real.sqrt b := by
  unfold sd centered
  rw [Real.sqrt_div' _ hb.le]
  rfl

private theorem agree28 (x y : Col n) {b : ℝ} (hb : 0 < b) :
    sampleCor x y b = sampleCorr x y := by
  unfold sampleCor
  rw [form28 _ hb,form28 _ hb]
  have e : b * (sampleScale x / Real.sqrt b) * (sampleScale y / Real.sqrt b) =
      sampleScale x * sampleScale y := by
    have h := Real.sqrt_pos.mpr hb
    field_simp
    rw [Real.sq_sqrt hb.le]
    ring
  rw [e]
  rfl

private theorem constant28 (x y : Col n) (hx : (∑ i, x i) = 0) (hy : sampleScale y = 0) :
    cross x y = 0 := by
  have he : (∑ i, (y i - sampleMean y)^2) = 0 :=
    (Real.sqrt_eq_zero (by positivity)).mp hy
  have ec (i : Fin n) : y i = sampleMean y := by
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp he i (Finset.mem_univ _)))
  unfold cross
  calc
    _ = ∑ i, x i * sampleMean y :=
      Finset.sum_congr rfl fun i _ => congrArg _ (ec i)
    _ = 0 := by rw [← Finset.sum_mul,hx,zero_mul]

private theorem rescale28 (x : Col n) {c : ℝ} (hc : 0 < c) :
    sampleScale (c • x) = c * sampleScale x ∧
    ∀ y : Col n, sampleCorr (c • x) y = sampleCorr x y := by
  have m : sampleMean (c • x) = c * sampleMean x := by
    simp only [sampleMean,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_div_assoc]
  have e (i : Fin n) : (c • x) i - sampleMean (c • x) = c * (x i - sampleMean x) := by
    rw [m,mul_sub]
    rfl
  have r : sampleScale (c • x) = c * sampleScale x := by
    unfold sampleScale
    simp only [e,mul_pow,← Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc.le]
  refine ⟨r,?_⟩
  intro y
  unfold sampleCorr
  simp only [e,mul_assoc,← Finset.mul_sum,r]
  rw [mul_div_mul_left _ _ hc.ne']

theorem solution : Audit.A10236.claim_28 ↔ Audit.A10236s28.claim_1 := by
  constructor
  · intro h n p X y hX
    have hn : (1:ℝ) < n := by exact_mod_cast hX.1
    have hp : 0 < (n:ℝ)-1 := sub_pos.mpr hn
    funext j
    let x := fun i => X i j
    have hz : (∑ i, x i) = 0 := by
      exact (div_eq_zero_iff.mp (hX.2 j).1).resolve_right (by linarith)
    have hs : sd x (n-1) = 1 := by
      rw [form28 _ hp]
      exact (hX.2 j).2
    change cross x y = ((n:ℝ)-1)*sampleStd y*sampleCorr x y
    by_cases hy : sampleScale y = 0
    · rw [constant28 x y hz hy]
      simp [sampleStd,hy]
    · have a : 0 < sampleScale y := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hy)
      have b : 0 < sd y (n - 1) := by rw [form28 _ hp];exact div_pos a (Real.sqrt_pos.mpr hp)
      have e := h n hX.1 x y _ (Or.inr rfl) hz hs b
      rw [form28 y hp,agree28 x y hp] at e
      exact e
  · intro h n hn x y b hb hx hs _
    have hg : (1:ℝ) < n := by exact_mod_cast (show 1 < n from hn)
    have hp : 0 < (n:ℝ)-1 := sub_pos.mpr hg
    have hb' : 0 < b := by rcases hb with rfl|rfl <;> linarith
    have sx : sampleScale x = Real.sqrt b := by
      rw [form28 x hb'] at hs
      exact (div_eq_one_iff_eq (Real.sqrt_pos.mpr hb').ne').mp hs
    let c := Real.sqrt ((n:ℝ)-1) / Real.sqrt b
    have hc : 0 < c := div_pos (Real.sqrt_pos.mpr hp) (Real.sqrt_pos.mpr hb')
    let M : Design n 1 := fun i _ => (c • x) i
    have hm : columnStandardized M := by
      refine ⟨hn,?_⟩
      intro j
      change sampleMean (c • x) = 0 ∧ sampleStd (c • x) = 1
      constructor
      · simp only [sampleMean,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hx,mul_zero,zero_div]
      · unfold sampleStd
        rw [(rescale28 x hc).1,sx]
        unfold c
        rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hb').ne',div_self (Real.sqrt_pos.mpr hp).ne']
    have e := congrFun (h n 1 M y hm) 0
    change cross (c • x) y = ((n:ℝ)-1)*sampleStd y*sampleCorr (c • x) y at e
    have cy : cross (c • x) y = c * cross x y := by
      simp [cross,mul_assoc,Finset.mul_sum]
    rw [cy,(rescale28 x hc).2 y] at e
    apply mul_left_cancel₀ hc.ne'
    rw [e,agree28 _ _ hb',form28 _ hb']
    unfold sampleStd c
    have h1 := Real.sqrt_pos.mpr hp
    have h2 := Real.sqrt_pos.mpr hb'
    field_simp
    rw [Real.sq_sqrt hp.le,Real.sq_sqrt hb'.le] <;> ring

end Sub.S10236s28
