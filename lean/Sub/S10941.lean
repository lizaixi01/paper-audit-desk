import Audit.A10858
import Audit.A10858s1
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10941

open Matrix Audit.A10858 Audit.A10858s1
private theorem lossEq {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ) (t : ℝ)
    (b : Fin p → ℝ) : lassoCost X y t b = lassoLoss X y t b := by
  simp only [lassoCost, lassoLoss, dotProduct, Pi.sub_apply, mulVec, sq]
  ring

private theorem restricted : Audit.A10858.claim_1 → Audit.A10858s1.claim_1 := by
  intro h N p X y _hp hn _cx _cy hr hd b hb j t ht
  have hinj : Function.Injective X.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have h0 := X.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at h0
    unfold Matrix.rank at hr
    omega
  have hb' : ∀ t : ℝ, 0 ≤ t → lassoFit X y t (b t) := by
    intro s hs w
    simp only [lossEq]
    exact hb s hs w
  exact ((h N p X y hn hinj hd).2 b hb' j t ht).2


variable {n p : ℕ}

private theorem gramPos (X : Matrix (Fin n) (Fin p) ℝ) (h : Function.Injective X.mulVec) :
    PosDef (Xᵀ * X) := by
  have he : Xᴴ = Xᵀ := by ext; simp
  rw [← he]
  exact PosDef.conjTranspose_mul_self X h

private theorem gramLeft (X : Matrix (Fin n) (Fin p) ℝ) (h : Function.Injective X.mulVec) :
    (Xᵀ * X)⁻¹ * (Xᵀ * X) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (gramPos X h).det_pos.ne')

private theorem hasFit (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (hi : Function.Injective X.mulVec) (t : ℝ) (ht : 0 ≤ t) :
    ∃ b, lassoFit X y t b := by
  let u := lassoCost X y t 0
  let R := Real.sqrt (2 * u)
  let S : Set (Fin n → ℝ) := Set.Icc (fun _ => -R) (fun _ => R)
  let g : (Fin n → ℝ) → Fin p → ℝ :=
    fun z => (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (y - z))
  have hc : Continuous g := by
    exact continuous_const.matrix_mulVec (continuous_const.matrix_mulVec (continuous_const.sub continuous_id))
  have hk : IsCompact (g '' S) := isCompact_Icc.image hc
  have hsub : ∀ b, lassoCost X y t b ≤ u → b ∈ g '' S := by
    intro b hb
    let z := y - X *ᵥ b
    have hbound : z ⬝ᵥ z ≤ 2*u := by
      change z ⬝ᵥ z / 2 + t * ∑ j, |b j| ≤ u at hb
      linarith [mul_nonneg ht (Finset.sum_nonneg (s := Finset.univ) (fun j _ => abs_nonneg (b j)))]
    have hz : ∀ i, |z i| ≤ R := by
      intro i
      have hi' : (z i)^2 ≤ 2*u := by
        rw [pow_two]
        exact le_trans (Finset.single_le_sum (f := fun j => z j * z j)
          (fun j _ => mul_self_nonneg (z j)) (Finset.mem_univ i)) hbound
      exact (Real.sqrt_sq_eq_abs (z i)) ▸ Real.sqrt_le_sqrt hi'
    refine ⟨z, ⟨fun i => (abs_le.mp (hz i)).1, fun i => (abs_le.mp (hz i)).2⟩, ?_⟩
    dsimp only [g, z]
    rw [sub_sub_cancel, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, gramLeft X hi, one_mulVec]
  have hf : Continuous (fun b => lassoCost X y t b) := by
    simp only [lassoCost, dotProduct, Pi.sub_apply, mulVec]
    fun_prop
  obtain ⟨b, _, hmin⟩ := hk.exists_isMinOn ⟨0,hsub 0 le_rfl⟩ hf.continuousOn
  refine ⟨b, fun z => ?_⟩
  by_cases h : lassoCost X y t z ≤ u
  · exact hmin (hsub z h)
  · exact le_trans (hmin (hsub 0 le_rfl)) (le_of_not_ge h)

private theorem moving (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (t : ℝ) (b : Fin p → ℝ) (hb : lassoFit X y t b) (j : Fin p) (a : ℝ) :
    0 ≤ (∑ i, (X i j)^2) / 2 * a^2 - corr X y b j * a + t * (|b j + a| - |b j|) := by
  let w : Fin p → ℝ := b + Pi.single j a
  have hw : ∑ k, |w k| = (∑ k, |b k|) + (|b j + a| - |b j|) := by
    have e : ∀ k, |w k| = |b k| + if k = j then |b j + a| - |b j| else 0 := by
      intro k
      by_cases hk : k = j
      · subst k; simp [w]
      · simp [w, hk]
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  let r := y - X *ᵥ b
  have hz : ∀ i, (y - X *ᵥ w) i = r i - X i j * a := by
    intro i
    simp only [w, mulVec_add, Pi.sub_apply, Pi.add_apply, r]
    change y i - ((X *ᵥ b) i + X.row i ⬝ᵥ Pi.single j a) = _
    rw [dotProduct_single]
    simp [Matrix.row]; ring
  have hd : (y-X *ᵥ w) ⬝ᵥ (y-X *ᵥ w) =
      r ⬝ᵥ r + (∑ i, (X i j)^2) * a^2 - 2 * corr X y b j * a := by
    change (∑ i, (y - X *ᵥ w) i * (y - X *ᵥ w) i) =
      (∑ i, r i * r i) + (∑ i, (X i j)^2) * a^2 - 2 * (∑ i, X i j * r i) * a
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, hz]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hv := hb w
  unfold lassoCost at hv
  rw [hd, hw] at hv
  change r ⬝ᵥ r / 2 + t * ∑ k, |b k| ≤ _ at hv
  linarith only [hv]

private theorem tiny {z K R : ℝ} (hr : 0 < R)
    (h : ∀ a : ℝ, 0 < a → a ≤ R → z * a ≤ K * a^2) : z ≤ 0 := by
  by_contra! hz
  let a := min R (z / (|K| + 1))
  have ha : 0 < a := lt_min hr (by positivity)
  have d : a * (|K| + 1) ≤ z := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have u := h a ha (min_le_left _ _)
  have e : z ≤ K * a := (mul_le_mul_iff_left₀ ha).mp (by nlinarith only [u])
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self K) ha.le]

private theorem kkt (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (b : Fin p → ℝ) (hb : lassoFit X y t b) (j : Fin p) :
    -t ≤ corr X y b j ∧ corr X y b j ≤ t ∧
    (0 < b j → t ≤ corr X y b j) ∧ (b j < 0 → corr X y b j ≤ -t) := by
  let q := (∑ i, (X i j)^2) / 2
  have alt : ∀ a : ℝ, 0 ≤ q * a^2 - corr X y b j * a + t * (|b j + a| - |b j|) :=
    moving X y t b hb j
  refine ⟨sub_nonpos.mp ?_, sub_nonpos.mp ?_, ?_, ?_⟩
  · apply tiny (K := q) zero_lt_one
    intro a ha _
    have aux := abs_add_le (b j) (-a)
    rw [abs_neg, abs_of_pos ha] at aux
    nlinarith only [alt (-a), mul_le_mul_of_nonneg_left aux ht]
  · apply tiny (K := q) zero_lt_one
    intro a ha _
    have aux := abs_add_le (b j) a
    rw [abs_of_pos ha] at aux
    nlinarith only [alt a, mul_le_mul_of_nonneg_left aux ht]
  · intro hbj
    apply sub_nonpos.mp
    apply tiny (K := q) hbj
    intro a ha has
    have hyp := alt (-a)
    rw [abs_of_nonneg (show 0 ≤ b j + -a by linarith), abs_of_pos hbj] at hyp
    nlinarith only [hyp]
  · intro hbj
    apply sub_nonpos.mp
    apply tiny (K := q) (neg_pos.mpr hbj)
    intro a ha has
    have hyp := alt a
    rw [abs_of_nonpos (show b j + a ≤ 0 by linarith), abs_of_neg hbj] at hyp
    nlinarith only [hyp]

private theorem clampedRow (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : PosDef A) (hD : rowDominant A) (u : Fin p → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hc : ∀ k, |u k| ≤ δ) (j : Fin p) :
    A j j * (u j - δ) ≤ (A *ᵥ u) j ∧ (A *ᵥ u) j ≤ A j j * (u j + δ) := by
  have hd := hD j
  rw [abs_of_pos (hA.diag_pos (i := j))] at hd
  have hsum : |∑ k ∈ Finset.univ.erase j, A j k * u k| ≤ A j j * δ := calc
    _ ≤ ∑ k ∈ Finset.univ.erase j, |A j k * u k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.univ.erase j, |A j k| * δ := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hc k) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hd hδ
  change A j j * (u j - δ) ≤ ∑ k, A j k * u k ∧
    (∑ k, A j k * u k) ≤ A j j * (u j + δ)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  exact ⟨by linarith [(abs_le.mp hsum).1], by linarith [(abs_le.mp hsum).2]⟩

private theorem barrier (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : PosDef A) (hD : rowDominant A) (d : Fin p → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hu : ∀ j, δ < d j → (A *ᵥ d) j ≤ 0) (hl : ∀ j, d j < -δ → 0 ≤ (A *ᵥ d) j) :
    ∀ j, |d j| ≤ δ := by
  let u : Fin p → ℝ := fun i => min δ (max (-δ) (d i))
  have hcap : ∀ i, |u i| ≤ δ := fun i =>
    abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  suffices h : d - u = 0 by rw [sub_eq_zero.mp h]; exact hcap
  by_contra hne
  have hpos : 0 < (d - u) ⬝ᵥ A *ᵥ (d - u) := by
    simpa using hA.dotProduct_mulVec_pos hne
  refine (not_le.mpr hpos) ?_
  rw [mulVec_sub, dotProduct]
  apply Finset.sum_nonpos
  intro i _
  simp only [Pi.sub_apply]
  obtain ⟨ha,hb⟩ := clampedRow A hA hD u δ hδ hcap i
  by_cases hh : δ < d i
  · have e : u i = δ := min_eq_left (hh.le.trans (le_max_right _ _))
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (sub_nonpos.mpr ((hu i hh).trans (by rw [e,sub_self,mul_zero] at ha; exact ha)))
  by_cases ll : d i < -δ
  · have e : u i = -δ := by simp [u, max_eq_left ll.le, min_eq_right (show -δ ≤ δ by linarith)]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (sub_nonneg.mpr (le_trans (by rw [e,neg_add_cancel,mul_zero] at hb; exact hb) (hl i ll)))
  have e : u i = d i := by simp [u, max_eq_right (le_of_not_gt ll), min_eq_right (le_of_not_gt hh)]
  rw [e, sub_self, zero_mul]

private theorem globalBound (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (hi : Function.Injective X.mulVec) (hD : rowDominant (Xᵀ * X)⁻¹)
    (B : ℝ → Fin p → ℝ) (hb : ∀ t, 0 ≤ t → lassoFit X y t (B t))
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∀ j, |corr X y (B s) j - corr X y (B t) j| ≤ |s - t| := by
  let A := (Xᵀ * X)⁻¹
  let d := corr X y (B s) - corr X y (B t)
  have he : A *ᵥ d = B t - B s := by
    have diff : y-X *ᵥ B s - (y-X *ᵥ B t) = X *ᵥ (B t - B s) := by
      rw [mulVec_sub]
      abel
    dsimp only [d, A, corr]
    rw [← mulVec_sub, diff, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, gramLeft X hi, one_mulVec]
  apply barrier A (gramPos X hi).inv hD d |s - t| (abs_nonneg _)
  · intro j hj
    change |s - t| < corr X y (B s) j - corr X y (B t) j at hj
    rw [he, Pi.sub_apply, sub_nonpos]
    obtain ⟨_,h1,_,h2⟩ := kkt X y s hs _ (hb s hs) j
    obtain ⟨h3,_,h4,_⟩ := kkt X y t ht _ (hb t ht) j
    have k1 : B t j ≤ 0 := le_of_not_gt fun h =>
      by linarith [h4 h, le_abs_self (s - t)]
    have k2 : 0 ≤ B s j := le_of_not_gt fun h =>
      by linarith [h2 h, neg_le_abs (s - t)]
    exact k1.trans k2
  · intro j hj
    change corr X y (B s) j - corr X y (B t) j < -|s - t| at hj
    rw [he, Pi.sub_apply, sub_nonneg]
    obtain ⟨h1,_,h2,_⟩ := kkt X y s hs _ (hb s hs) j
    obtain ⟨_,h3,_,h4⟩ := kkt X y t ht _ (hb t ht) j
    have k1 : B s j ≤ 0 := le_of_not_gt fun h =>
      by linarith [h2 h, neg_le_abs (s - t)]
    have k2 : 0 ≤ B t j := le_of_not_gt fun h =>
      by linarith [h4 h, le_abs_self (s - t)]
    exact k1.trans k2

private noncomputable def doubleRows (z : Fin n → ℝ) : Fin (n+n) → ℝ :=
  Fin.append (fun i => Real.sqrt (1/2) * z i) (fun i => -(Real.sqrt (1/2) * z i))

private noncomputable def centered (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin (n+n)) (Fin p) ℝ := Matrix.of fun i j => doubleRows (fun k => X k j) i

private theorem doubleZero (z : Fin n → ℝ) : (∑ i, doubleRows z i) = 0 := by
  rw [Fin.sum_univ_add]
  simp only [doubleRows, Fin.append_left, Fin.append_right, Finset.sum_neg_distrib, add_neg_cancel]

private theorem doubleDot (z w : Fin n → ℝ) :
    doubleRows z ⬝ᵥ doubleRows w = z ⬝ᵥ w := by
  unfold dotProduct
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [doubleRows, Fin.append_left, Fin.append_right, neg_mul_neg]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 1 / 2 by norm_num)
  linear_combination 2 * z i * w i * hs

private theorem doubleGram (X : Matrix (Fin n) (Fin p) ℝ) :
    (centered X)ᵀ * centered X = Xᵀ * X := by
  ext i j
  exact doubleDot (fun k => X k i) (fun k => X k j)

private theorem doubleRes (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (v : Fin p → ℝ) :
    doubleRows y - centered X *ᵥ v = doubleRows (y - X *ᵥ v) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [Pi.sub_apply, centered, doubleRows, Fin.append_left, mulVec, dotProduct, of_apply,
      mul_sub, Finset.mul_sum, mul_assoc]
  · simp only [Pi.sub_apply, centered, doubleRows, Fin.append_right, mulVec, dotProduct, of_apply,
      neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.mul_sum, mul_assoc]
    ring

private theorem doubleLoss (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (t : ℝ) (v : Fin p → ℝ) :
    lassoLoss (centered X) (doubleRows y) t v = lassoCost X y t v := by
  rw [← lossEq, lassoCost, doubleRes, doubleDot]
  rfl

private theorem doubleCor (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (b : ℝ → Fin p → ℝ) (j : Fin p) :
    residualCor (centered X) (doubleRows y) b j = fun t => corr X y (b t) j := by
  funext t
  change doubleRows (fun k => X k j) ⬝ᵥ (doubleRows y - centered X *ᵥ b t) = _
  rw [doubleRes, doubleDot]
  rfl

private theorem doubleRaw (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (k : Fin p) :
    (∑ i, centered X i k * doubleRows y i) = (Xᵀ *ᵥ y) k :=
  doubleDot (fun i => X i k) y

private theorem transported : Audit.A10858s1.claim_1 → Audit.A10858.claim_1 := by
  intro h N P X y hn hinj hd
  refine ⟨hasFit X y hinj, ?_⟩
  intro B hb j t ht
  refine ⟨fun s hs => globalBound X y hinj hd B hb s t hs ht j, ?_⟩
  have hr : (centered X).rank = P := by
    have hker : Function.Injective (centered X).mulVecLin := by
      intro u v hu
      change centered X *ᵥ u = centered X *ᵥ v at hu
      apply (gramPos X hinj).mulVec_injective
      rw [← doubleGram, ← mulVec_mulVec, ← mulVec_mulVec, hu]
    have h0 := (centered X).mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr hker, finrank_bot, Module.finrank_pi, Fintype.card_fin] at h0
    exact (Nat.add_zero _).symm.trans h0
  have hb' : ∀ r : ℝ, 0 ≤ r → ∀ w, lassoLoss (centered X) (doubleRows y) r (B r) ≤
      lassoLoss (centered X) (doubleRows y) r w := by
    intro r hr' w
    rw [doubleLoss, doubleLoss]
    exact hb r hr' w
  have hh := h (N+N) P (centered X) (doubleRows y) (Nat.zero_lt_of_lt j.isLt)
    (by omega) (fun k => doubleZero (fun i => X i k)) (doubleZero y) hr
    (by rw [doubleGram]; exact hd) B hb' j t ht
  simp only [doubleCor, doubleRaw] at hh
  exact hh

theorem solution : Audit.A10858.claim_1 ↔ Audit.A10858s1.claim_1 :=
  ⟨restricted, transported⟩

end Sub.S10941
