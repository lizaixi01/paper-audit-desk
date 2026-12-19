import Mathlib
import Audit.A7118

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7693

open Audit.A7118

lemma c4_abs_sum {ι : Type} [Fintype ι] (p : ℝ) (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) :
    lpNormOn p Finset.univ z = (∑ i, z i ^ p) ^ (1 / p) := by
  simp only [lpNormOn]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (hz i)]

lemma c4_rpow_div {p S : ℝ} (hp : 0 < p) (hS : 0 ≤ S) : (S ^ (1 / p)) ^ p = S := by
  have hp0 : p ≠ 0 := ne_of_gt hp
  rw [← Real.rpow_mul hS]
  have h : 1 / p * p = 1 := by field_simp
  rw [h, Real.rpow_one]

lemma c4_scale {ι : Type} [Fintype ι] {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (z : ι → ℝ) :
    lpNormOn p Finset.univ (c • z) = c * lpNormOn p Finset.univ z := by
  have hp0 : p ≠ 0 := ne_of_gt hp
  simp only [lpNormOn, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  rw [show (∑ i, (c * |z i|) ^ p) = c ^ p * ∑ i, |z i| ^ p by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Real.mul_rpow hc (abs_nonneg (z i))]
  rw [Real.mul_rpow (Real.rpow_nonneg hc p)
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (z i)) p)]
  rw [← Real.rpow_mul hc]
  have h : p * (1 / p) = 1 := by field_simp
  rw [h, Real.rpow_one]

lemma c4_norm_eq_one {ι : Type} [Fintype ι] {p : ℝ} (hp : 0 < p) {z : ι → ℝ}
    (hz : ∀ i, 0 ≤ z i) (h : ∑ i, z i ^ p = 1) : lpNormOn p Finset.univ z = 1 := by
  rw [c4_abs_sum p z hz, h, Real.one_rpow]

lemma c4_sum_eq_one {ι : Type} [Fintype ι] {p : ℝ} (hp : 0 < p) {z : ι → ℝ}
    (hz : ∀ i, 0 ≤ z i) (h : lpNormOn p Finset.univ z = 1) : ∑ i, z i ^ p = 1 := by
  have hp0 : p ≠ 0 := ne_of_gt hp
  rw [c4_abs_sum p z hz] at h
  have hS : 0 ≤ ∑ i, z i ^ p := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hz i) p
  calc ∑ i, z i ^ p = (∑ i, z i ^ p) ^ (1 / p * p) := by
        rw [show 1 / p * p = 1 by field_simp, Real.rpow_one]
    _ = ((∑ i, z i ^ p) ^ (1 / p)) ^ p := Real.rpow_mul hS _ _
    _ = 1 := by rw [h, Real.one_rpow]

lemma c4_combo_le {p a b t : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t) * a + t * b) ^ p ≤ (1 - t) * a ^ p + t * b ^ p := by
  have h := (convexOn_rpow hp.le).2 ha hb (by linarith : (0:ℝ) ≤ 1 - t) ht0.le
    (by ring : 1 - t + t = 1)
  simpa [smul_eq_mul] using h

lemma c4_combo_eq {p a b t : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t) * a + t * b) ^ p = (1 - t) * a ^ p + t * b ^ p ↔ a = b := by
  constructor
  · intro h
    by_contra hne
    have hlt := (strictConvexOn_rpow hp).2 ha hb hne (by linarith : (0:ℝ) < 1 - t) ht0
      (by ring : 1 - t + t = 1)
    simp only [smul_eq_mul] at hlt
    linarith
  · rintro rfl
    have h1 : (1 - t) * a + t * a = a := by ring
    have h2 : (1 - t) * a ^ p + t * a ^ p = a ^ p := by ring
    rw [h1, h2]

lemma c4_sum_combo {ι : Type} [Fintype ι] {p t : ℝ} (hp : 1 < p) {u v : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i ^ p = 1) (hv1 : ∑ i, v i ^ p = 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∑ i, ((1 - t) * u i + t * v i) ^ p ≤ 1 ∧
      (∑ i, ((1 - t) * u i + t * v i) ^ p = 1 ↔ u = v) := by
  have hle : ∀ i ∈ Finset.univ,
      ((1 - t) * u i + t * v i) ^ p ≤ (1 - t) * u i ^ p + t * v i ^ p :=
    fun i _ => c4_combo_le hp (hu i) (hv i) ht0 ht1
  have hR : ∑ i, ((1 - t) * u i ^ p + t * v i ^ p) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu1, hv1]
    ring
  have hsum : ∑ i, ((1 - t) * u i + t * v i) ^ p ≤ 1 :=
    (Finset.sum_le_sum hle).trans_eq hR
  refine ⟨hsum, ?_⟩
  constructor
  · intro h
    have h' : ∑ i, ((1 - t) * u i + t * v i) ^ p = ∑ i, ((1 - t) * u i ^ p + t * v i ^ p) :=
      h.trans hR.symm
    have hall := (Finset.sum_eq_sum_iff_of_le hle).1 h'
    funext i
    exact (c4_combo_eq hp (hu i) (hv i) ht0 ht1).1 (hall i (Finset.mem_univ i))
  · rintro rfl
    have h1 : ∀ i, (1 - t) * u i + t * u i = u i := fun i => by ring
    simp only [h1]
    exact hu1


lemma c4_norm_combo {ι : Type} [Fintype ι] {p t : ℝ} (hp : 1 < p) {u v : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : lpNormOn p Finset.univ u = 1) (hv1 : lpNormOn p Finset.univ v = 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    lpNormOn p Finset.univ (fun i => (1 - t) * u i + t * v i) ≤ 1 ∧
      (lpNormOn p Finset.univ (fun i => (1 - t) * u i + t * v i) = 1 ↔ u = v) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hu' := c4_sum_eq_one hp0 hu hu1
  have hv' := c4_sum_eq_one hp0 hv hv1
  have hnn : ∀ i, 0 ≤ (1 - t) * u i + t * v i := fun i =>
    add_nonneg (mul_nonneg (sub_nonneg.2 ht1.le) (hu i)) (mul_nonneg ht0.le (hv i))
  have key := c4_sum_combo hp hu hv hu' hv' ht0 ht1
  rw [c4_abs_sum p _ hnn]
  constructor
  · have h := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hnn i) p) key.1
      (by positivity : (0:ℝ) ≤ 1 / p)
    rwa [Real.one_rpow] at h
  · constructor
    · intro h
      have h1 : ∑ i, ((1 - t) * u i + t * v i) ^ p = 1 := by
        have h2 : ((∑ i, ((1 - t) * u i + t * v i) ^ p) ^ (1 / p)) ^ p = 1 ^ p := by rw [h]
        rwa [c4_rpow_div hp0 (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hnn i) p),
          Real.one_rpow] at h2
      exact key.2.1 h1
    · intro h
      rw [h]
      have h1 : ∀ i, (1 - t) * v i + t * v i = v i := fun i => by ring
      simp only [h1]
      rw [c4_abs_sum p v hv] at hv1
      exact hv1

lemma c4_eq_cond {ι : Type} [Fintype ι] {p : ℝ} (hp : 1 < p) {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (heq : lpNormOn p Finset.univ (x + y) =
      lpNormOn p Finset.univ x + lpNormOn p Finset.univ y) :
    ∃ α : ℝ, 0 < α ∧ x = α • y := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hxpos : 0 < lpNormOn p Finset.univ x := by
    obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hx0
    have hlt : 0 < x i0 := lt_of_le_of_ne (hx i0) (Ne.symm hi0)
    have h0 : 0 < x i0 ^ p := Real.rpow_pos_of_pos hlt p
    have hle : x i0 ^ p ≤ ∑ i, x i ^ p :=
      Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hx i) p) (Finset.mem_univ i0)
    rw [c4_abs_sum p x hx]
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le h0 hle) _
  have hypos : 0 < lpNormOn p Finset.univ y := by
    obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hy0
    have hlt : 0 < y i0 := lt_of_le_of_ne (hy i0) (Ne.symm hi0)
    have h0 : 0 < y i0 ^ p := Real.rpow_pos_of_pos hlt p
    have hle : y i0 ^ p ≤ ∑ i, y i ^ p :=
      Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hy i) p) (Finset.mem_univ i0)
    rw [c4_abs_sum p y hy]
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le h0 hle) _
  set A : ℝ := lpNormOn p Finset.univ x with hA
  set B : ℝ := lpNormOn p Finset.univ y with hB
  have hApos : 0 < A := by rw [hA]; exact hxpos
  have hBpos : 0 < B := by rw [hB]; exact hypos
  have hCpos : 0 < A + B := add_pos hApos hBpos
  set t : ℝ := B / (A + B) with ht
  have ht0 : 0 < t := by rw [ht]; exact div_pos hBpos hCpos
  have ht1 : t < 1 := by rw [ht, div_lt_one hCpos]; linarith
  have h1t : 1 - t = A / (A + B) := by rw [ht]; field_simp; ring
  set u : ι → ℝ := (1 / A) • x with hu
  set v : ι → ℝ := (1 / B) • y with hv
  have hu_nn : ∀ i, 0 ≤ u i := by
    intro i; rw [hu]; simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (hx i)
  have hv_nn : ∀ i, 0 ≤ v i := by
    intro i; rw [hv]; simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (hy i)
  have hu1 : lpNormOn p Finset.univ u = 1 := by
    rw [hu, c4_scale hp0 (by positivity : (0:ℝ) ≤ 1 / A) x, hA]
    rw [one_div, inv_mul_cancel₀ (ne_of_gt hxpos)]
  have hv1 : lpNormOn p Finset.univ v = 1 := by
    rw [hv, c4_scale hp0 (by positivity : (0:ℝ) ≤ 1 / B) y, hB]
    rw [one_div, inv_mul_cancel₀ (ne_of_gt hypos)]
  have hw : (fun i => (1 - t) * u i + t * v i) = (1 / (A + B)) • (x + y) := by
    funext i
    rw [hu, hv]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h1t, ht]
    field_simp
  have hw1 : lpNormOn p Finset.univ (fun i => (1 - t) * u i + t * v i) = 1 := by
    rw [hw, c4_scale hp0 (by positivity : (0:ℝ) ≤ 1 / (A + B)) (x + y)]
    have hAB : lpNormOn p Finset.univ (x + y) = A + B := by rw [hA, hB]; exact heq
    rw [hAB]
    field_simp
  have hst := c4_norm_combo hp hu_nn hv_nn hu1 hv1 ht0 ht1
  have huv : u = v := hst.2.1 hw1
  have hxy : x = (A / B) • y := by
    ext i
    have hi := congrFun huv i
    rw [hu, hv] at hi
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp at hi ⊢
    exact hi
  exact ⟨A / B, div_pos hApos hBpos, hxy⟩

theorem prove_claim_4 : Audit.A7118.claim_4 := by
  intro ι _ p hp x y hx hy
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  constructor
  · rw [c4_abs_sum p (x + y) (fun i => add_nonneg (hx i) (hy i)),
        c4_abs_sum p x hx, c4_abs_sum p y hy]
    simpa using Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := x) (g := y) hp.le
      (fun i _ => hx i) (fun i _ => hy i)
  · intro hx0 hy0
    constructor
    · intro heq
      exact c4_eq_cond hp hx hy hx0 hy0 heq
    · rintro ⟨α, hα, rfl⟩
      have hsum : α • y + y = (α + 1) • y := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsum, c4_scale hp0 (by linarith : (0:ℝ) ≤ α + 1) y, c4_scale hp0 hα.le y]
      ring

end Sub.S7693
