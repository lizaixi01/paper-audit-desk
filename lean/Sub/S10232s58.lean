import Mathlib
import Audit.A10232
import Audit.A10232s58

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s58

open Matrix MeasureTheory

private lemma soft_eq (δ t : ℝ) (hδ : 0 ≤ δ) :
    Audit.A10232.soft t δ = Audit.A10232s58.softThreshold δ t := by
  unfold Audit.A10232.soft Audit.A10232s58.softThreshold
  by_cases hle : |t| ≤ δ
  · simp [hle]
  · push_neg at hle
    simp only [not_le.mpr hle, ↓reduceIte]
    by_cases hpos : 0 < t
    · have ht : |t| = t := abs_of_pos hpos
      have hnotlt : ¬ t < 0 := not_lt.mpr hpos.le
      have hne0 : t ≠ 0 := hpos.ne'
      simp only [hpos, hnotlt, hne0, ↓reduceIte, ht, mul_one]
      exact max_eq_left (by linarith)
    · have hneg : t < 0 := lt_of_le_of_ne (le_of_not_gt hpos) fun h0 => by
        subst h0; simp at hle; linarith
      have ht : |t| = -t := abs_of_neg hneg
      simp only [hpos, hneg, ↓reduceIte, ht]
      rw [max_eq_left (by linarith)]
      ring

private lemma hard_eq (δ t : ℝ) :
    Audit.A10232.hard t δ = Audit.A10232s58.hardThreshold δ t := by
  unfold Audit.A10232.hard Audit.A10232s58.hardThreshold
  by_cases hle : |t| ≤ δ
  · simp [hle, not_lt.mpr hle]
  · push_neg at hle
    simp [hle, not_le.mpr hle]

private lemma soft_unique_coord {δ t v : ℝ} (hδ : 0 ≤ δ)
    (hfe : |t - v| ≤ δ)
    (hmin : |v| ≤ |Audit.A10232s58.softThreshold δ t|) :
    v = Audit.A10232s58.softThreshold δ t := by
  unfold Audit.A10232s58.softThreshold at hmin ⊢
  rw [abs_le] at hfe
  by_cases hle : |t| ≤ δ
  · simp only [hle, ↓reduceIte, abs_zero] at hmin ⊢
    exact abs_nonpos_iff.mp hmin
  · push_neg at hle
    simp only [not_le.mpr hle, ↓reduceIte] at hmin ⊢
    by_cases hpos : 0 < t
    · simp only [hpos, ↓reduceIte] at hmin ⊢
      have ht : |t| = t := abs_of_pos hpos
      rw [ht] at hle
      have hv_ge : t - δ ≤ v := by linarith
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hmin
      linarith
    · have hneg : t < 0 := lt_of_le_of_ne (le_of_not_gt hpos) fun h0 => by
        subst h0; simp at hle; linarith
      simp only [hpos, ↓reduceIte] at hmin ⊢
      have ht : |t| = -t := abs_of_neg hneg
      rw [ht] at hle
      have hv_le : v ≤ t + δ := by linarith
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hmin
      linarith

private lemma soft_feasible_coord (δ t : ℝ) (hδ : 0 ≤ δ) :
    |t - Audit.A10232s58.softThreshold δ t| ≤ δ := by
  unfold Audit.A10232s58.softThreshold
  by_cases hle : |t| ≤ δ
  · simp [hle]
  · push_neg at hle
    simp only [not_le.mpr hle, ↓reduceIte]
    by_cases hpos : 0 < t
    · simp only [hpos, ↓reduceIte, sub_sub_cancel, abs_of_nonneg hδ, le_refl]
    · simp only [hpos, ↓reduceIte, sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg,
        abs_of_nonneg hδ, le_refl]

private lemma soft_min_coord (δ t v : ℝ) (hδ : 0 ≤ δ) (hfe : |t - v| ≤ δ) :
    |Audit.A10232s58.softThreshold δ t| ≤ |v| := by
  unfold Audit.A10232s58.softThreshold
  rw [abs_le] at hfe
  by_cases hle : |t| ≤ δ
  · simp [hle]
  · push_neg at hle
    simp only [not_le.mpr hle, ↓reduceIte]
    by_cases hpos : 0 < t
    · simp only [hpos, ↓reduceIte]
      have ht : |t| = t := abs_of_pos hpos
      rw [ht] at hle
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
    · have hneg : t < 0 := lt_of_le_of_ne (le_of_not_gt hpos) fun h0 => by
        subst h0; simp at hle; linarith
      simp only [hpos, ↓reduceIte]
      have ht : |t| = -t := abs_of_neg hneg
      rw [ht] at hle
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith

private lemma hard_min_coord (δ t v : ℝ) (hδ : 0 ≤ δ) :
    (t - Audit.A10232s58.hardThreshold δ t) ^ 2 +
      δ ^ 2 * (if Audit.A10232s58.hardThreshold δ t = 0 then (0 : ℝ) else 1) ≤
    (t - v) ^ 2 + δ ^ 2 * (if v = 0 then (0 : ℝ) else 1) := by
  unfold Audit.A10232s58.hardThreshold
  by_cases hle : |t| ≤ δ
  · simp only [hle, ↓reduceIte, sub_zero]
    by_cases hv : v = 0
    · simp [hv]
    · simp only [hv, ↓reduceIte, mul_one]
      have htsq : t ^ 2 ≤ δ ^ 2 := by
        simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg hδ] using hle)
      nlinarith [sq_nonneg (t - v)]
  · push_neg at hle
    simp only [not_le.mpr hle, ↓reduceIte, sub_self, ne_eq, zero_pow (by decide : 2 ≠ 0), zero_add]
    have ht0 : t ≠ 0 := by intro h0; subst h0; simp at hle; linarith
    simp only [ht0, ↓reduceIte, mul_one]
    by_cases hv : v = 0
    · simp only [hv, ↓reduceIte, mul_zero, add_zero, sub_zero]
      have htsq : δ ^ 2 ≤ t ^ 2 := by
        simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg hδ] using hle.le)
      exact htsq
    · simp only [hv, ↓reduceIte, mul_one]
      nlinarith [sq_nonneg (t - v)]

private lemma ortho_residual_eq {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ)
    (hX : Xᵀ * X = 1) (y v : Fin p → ℝ) :
    Audit.A10232s58.squaredResidual X y v =
      ∑ j : Fin p, ((Xᵀ.mulVec y) j - v j) ^ 2 +
      (∑ i : Fin p, (y i) ^ 2 - ∑ j : Fin p, ((Xᵀ.mulVec y) j) ^ 2) := by
  have hXtX : ∀ u, Xᵀ.mulVec (X.mulVec u) = u := fun u => by
    rw [Matrix.mulVec_mulVec, hX, Matrix.one_mulVec]
  have hsq : ∀ u : Fin p → ℝ, (X.mulVec u) ⬝ᵥ (X.mulVec u) = u ⬝ᵥ u := fun u => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hX, Matrix.one_mulVec]
  have hcross : y ⬝ᵥ X.mulVec v = Xᵀ.mulVec y ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hl : Audit.A10232s58.squaredResidual X y v =
      (y - X.mulVec v) ⬝ᵥ (y - X.mulVec v) := by
    unfold Audit.A10232s58.squaredResidual dotProduct
    refine Finset.sum_congr rfl fun i _ => by simp [sq]
  rw [hl, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsq v, hcross]
  have hsym : X.mulVec v ⬝ᵥ y = Xᵀ.mulVec y ⬝ᵥ v := by rw [dotProduct_comm, hcross]
  rw [hsym]
  have hr : ∑ j : Fin p, ((Xᵀ.mulVec y) j - v j) ^ 2 =
      (Xᵀ.mulVec y - v) ⬝ᵥ (Xᵀ.mulVec y - v) := by
    unfold dotProduct; refine Finset.sum_congr rfl fun j _ => by simp [sq]
  rw [hr, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  have hr1 : ∑ i : Fin p, (y i) ^ 2 = y ⬝ᵥ y := by
    unfold dotProduct; refine Finset.sum_congr rfl fun i _ => by simp [sq]
  have hr2 : ∑ j : Fin p, ((Xᵀ.mulVec y) j) ^ 2 = Xᵀ.mulVec y ⬝ᵥ Xᵀ.mulVec y := by
    unfold dotProduct; refine Finset.sum_congr rfl fun j _ => by simp [sq]
  rw [hr1, hr2, dotProduct_comm v (Xᵀ.mulVec y)]
  ring

private lemma sameOrder_update (f : ℕ → ℝ) (p : ℕ) (c : ℝ) :
    Audit.A10232s58.SameOrder (fun q => if q = p then c else f q) f := by
  refine ⟨⟨1, one_pos, p + 1, fun n hn => ?_⟩, ⟨1, one_pos, p + 1, fun n hn => ?_⟩⟩ <;>
    simp [show n ≠ p by omega]

private lemma ortho_of_mul {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ) :
    Audit.A10232.orthogonal X ↔ Xᵀ * X = 1 := by
  constructor
  · intro h
    ext i j
    have := congr_fun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single, Matrix.col, Matrix.one_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using this
  · intro h v
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

theorem solution : Audit.A10232.claim_58 ↔ Audit.A10232s58.claim_1 := by
  constructor
  · intro h lam ricLevel hlam hric _ _ _ n p hp2 hpn σ hσ X hX β Ω _ μ hprob z hz ω
    subst hpn
    have hp : 0 < p := by omega
    have hX' : Audit.A10232.orthogonal X := (ortho_of_mul X).mpr hX
    have hlam_p : 0 < lam p := hlam p hp2
    have hric_p : 0 < ricLevel p := hric p hp2
    let y : Fin p → ℝ := X.mulVec β + z ω
    have hres_lam := h X y (lam p) σ hp hX' hlam_p hσ
    have hres_ric := h X y (ricLevel p) σ hp hX' hric_p hσ
    refine ⟨?_, ?_, ?_⟩
    · intro v
      constructor
      · intro ⟨hvfe, hvmin⟩
        have hsf := hres_lam.2.1
        have hsm : Audit.A10232s58.IsFeasible X y (Audit.A10232s58.softThresholdVector (lam p * σ) (Xᵀ.mulVec y)) (lam p * σ) := by
          intro j
          have := hsf j
          have hveq : (fun i => Audit.A10232.soft ((Xᵀ.mulVec y) i) (lam p * σ)) =
              Audit.A10232s58.softThresholdVector (lam p * σ) (Xᵀ.mulVec y) := by
            ext i; exact soft_eq (lam p * σ) ((Xᵀ.mulVec y) i) (mul_nonneg hlam_p.le hσ)
          rwa [hveq] at this
        have hle_sum : ∑ j : Fin p, |v j| ≤
            ∑ j : Fin p, |Audit.A10232s58.softThresholdVector (lam p * σ) (Xᵀ.mulVec y) j| :=
          hvmin _ hsm
        have hge_each : ∀ j : Fin p,
            |Audit.A10232s58.softThresholdVector (lam p * σ) (Xᵀ.mulVec y) j| ≤ |v j| := by
          intro j
          have hj := hvfe j
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hX, Matrix.one_mulVec] at hj
          exact soft_min_coord (lam p * σ) ((Xᵀ.mulVec y) j) (v j) (mul_nonneg hlam_p.le hσ) hj
        have heq_each : ∀ j : Fin p,
            |v j| = |Audit.A10232s58.softThresholdVector (lam p * σ) (Xᵀ.mulVec y) j| := by
          intro j
          have := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
            (f := fun j => |Audit.A10232s58.softThresholdVector (lam p * σ) (Xᵀ.mulVec y) j|)
            (g := fun j => |v j|)
            (fun i _ => hge_each i)
          exact (this.mp (le_antisymm (Finset.sum_le_sum fun i _ => hge_each i) hle_sum) j (Finset.mem_univ j)).symm
        ext j
        have hj := hvfe j
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hX, Matrix.one_mulVec] at hj
        exact soft_unique_coord (mul_nonneg hlam_p.le hσ) hj (heq_each j).le
      · intro hv
        subst hv
        have hs := hres_lam.2
        have hveq : Audit.A10232s58.softThresholdVector (lam p * σ) (Xᵀ.mulVec y) =
            fun i => Audit.A10232.soft ((Xᵀ.mulVec y) i) (lam p * σ) := by
          ext i
          exact (soft_eq (lam p * σ) ((Xᵀ.mulVec y) i) (mul_nonneg hlam_p.le hσ)).symm
        rw [hveq]
        exact ⟨hs.1, fun w hw => hs.2 w hw⟩
    · intro w
      have hhard := hres_ric.1 w
      have hheq : Audit.A10232s58.hardThresholdVector (ricLevel p * σ) (Xᵀ.mulVec y) =
          fun i => Audit.A10232.hard ((Xᵀ.mulVec y) i) (ricLevel p * σ) := by
        ext i; exact (hard_eq (ricLevel p * σ) ((Xᵀ.mulVec y) i)).symm
      have he2sq : ∀ v : Fin p → ℝ,
          Audit.A10232.e2 (y - X.mulVec v) = Audit.A10232s58.squaredResidual X y v := by
        intro v
        unfold Audit.A10232.e2 Audit.A10232s58.squaredResidual dotProduct
        refine Finset.sum_congr rfl fun i _ => by simp [sq]
      have hz0 : ∀ v : Fin p → ℝ,
          Audit.A10232.zerosCost v (ricLevel p ^ 2 * σ ^ 2) =
          ricLevel p ^ 2 * σ ^ 2 * Audit.A10232s58.l0Norm v := by
        intro v
        unfold Audit.A10232.zerosCost Audit.A10232s58.l0Norm
        congr 1
        have : (Finset.univ.filter fun i : Fin p => v i ≠ 0).card =
            ∑ i : Fin p, if v i = 0 then (0 : ℕ) else 1 := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun i _ => by by_cases hi : v i = 0 <;> simp [hi]
        rw [this]; push_cast
        refine Finset.sum_congr rfl fun i _ => by by_cases hi : v i = 0 <;> simp [hi]
      rw [hheq]
      simpa only [he2sq, hz0] using hhard
    · unfold Audit.A10232s58.IsFeasible
      have : y - X.mulVec β = z ω := by ext i; simp [y]
      rw [this]
  · intro h p X y l σ hp hX hl hσ
    have hXmul : Xᵀ * X = 1 := (ortho_of_mul X).mp hX
    by_cases hp2 : 2 ≤ p
    · let lam : ℕ → ℝ := fun q => if q = p then l else Real.sqrt (2 * Real.log (q : ℝ))
      have hlam_pos : ∀ q, 2 ≤ q → 0 < lam q := by
        intro q hq
        by_cases hqp : q = p
        · simp [lam, hqp, hl]
        · simp only [lam, hqp, ↓reduceIte]
          apply Real.sqrt_pos.mpr
          apply mul_pos (by norm_num)
          exact Real.log_pos (by exact_mod_cast (by omega : 1 < q))
      have hso : Audit.A10232s58.SameOrder lam (fun q => Real.sqrt (2 * Real.log (q : ℝ))) :=
        sameOrder_update _ p l
      have hso_self : Audit.A10232s58.SameOrder lam lam :=
        ⟨⟨1, one_pos, 0, fun _ _ => by simp⟩, ⟨1, one_pos, 0, fun _ _ => by simp⟩⟩
      let μ0 := Audit.A10232s58.gaussianNoiseLaw p σ
      haveI : IsProbabilityMeasure μ0 := by
        unfold μ0 Audit.A10232s58.gaussianNoiseLaw
        infer_instance
      let μ := μ0.map (ULift.up : (Fin p → ℝ) → ULift (Fin p → ℝ))
      have hm_up : Measurable (ULift.up : (Fin p → ℝ) → ULift (Fin p → ℝ)) :=
        MeasurableEquiv.ulift.symm.measurable
      have hm_down : Measurable (ULift.down : ULift (Fin p → ℝ) → Fin p → ℝ) :=
        MeasurableEquiv.ulift.measurable
      haveI : IsProbabilityMeasure μ := ⟨by
        rw [Measure.map_apply hm_up MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hres := h lam lam hlam_pos hlam_pos hso hso hso_self p p hp2 rfl σ hσ X hXmul 0 μ inferInstance ULift.down
        (by
          unfold Audit.A10232s58.HasGaussianNoise μ μ0
          rw [Measure.map_map hm_down hm_up]
          exact Measure.map_id) (ULift.up y)
      have hy0 : X.mulVec (0 : Fin p → ℝ) + y = y := by ext i; simp
      have hlam_eq : lam p = l := by simp [lam]
      simp only [hy0, hlam_eq] at hres
      refine ⟨?_, ?_⟩
      · intro v
        have hhard := hres.2.1 v
        have hheq : Audit.A10232s58.hardThresholdVector (l * σ) (Xᵀ.mulVec y) =
            fun i => Audit.A10232.hard ((Xᵀ.mulVec y) i) (l * σ) := by
          ext i; exact (hard_eq (l * σ) ((Xᵀ.mulVec y) i)).symm
        have he2sq : ∀ u : Fin p → ℝ,
            Audit.A10232.e2 (y - X.mulVec u) = Audit.A10232s58.squaredResidual X y u := by
          intro u
          unfold Audit.A10232.e2 Audit.A10232s58.squaredResidual dotProduct
          refine Finset.sum_congr rfl fun i _ => by simp [sq]
        have hz0 : ∀ u : Fin p → ℝ,
            Audit.A10232.zerosCost u (l ^ 2 * σ ^ 2) =
            l ^ 2 * σ ^ 2 * Audit.A10232s58.l0Norm u := by
          intro u
          unfold Audit.A10232.zerosCost Audit.A10232s58.l0Norm
          have : (Finset.univ.filter fun i : Fin p => u i ≠ 0).card =
              ∑ i : Fin p, if u i = 0 then (0 : ℕ) else 1 := by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun i _ => by by_cases hi : u i = 0 <;> simp [hi]
          rw [this]; push_cast
          have : l ^ 2 * σ ^ 2 = (l * σ) ^ 2 := by ring
          rw [this]
        rw [hheq] at hhard
        simpa only [he2sq, hz0] using hhard
      · have hds := (hres.1 (Audit.A10232s58.softThresholdVector (l * σ) (Xᵀ.mulVec y))).mpr rfl
        have hseq : Audit.A10232s58.softThresholdVector (l * σ) (Xᵀ.mulVec y) =
            fun i => Audit.A10232.soft ((Xᵀ.mulVec y) i) (l * σ) := by
          ext i; exact (soft_eq (l * σ) ((Xᵀ.mulVec y) i) (mul_nonneg hl.le hσ)).symm
        rw [hseq] at hds
        exact ⟨hds.1, fun w hw => hds.2 w hw⟩
    · -- p = 1 case
      have hδ : 0 ≤ l * σ := mul_nonneg hl.le hσ
      refine ⟨?_, ?_⟩
      · intro v
        have hheq : (fun i => Audit.A10232.hard ((Xᵀ.mulVec y) i) (l * σ)) =
            Audit.A10232s58.hardThresholdVector (l * σ) (Xᵀ.mulVec y) := by
          ext i; exact hard_eq (l * σ) ((Xᵀ.mulVec y) i)
        have he2sq : ∀ u : Fin p → ℝ,
            Audit.A10232.e2 (y - X.mulVec u) = Audit.A10232s58.squaredResidual X y u := by
          intro u
          unfold Audit.A10232.e2 Audit.A10232s58.squaredResidual dotProduct
          refine Finset.sum_congr rfl fun i _ => by simp [sq]
        have hz0 : ∀ u : Fin p → ℝ,
            Audit.A10232.zerosCost u (l ^ 2 * σ ^ 2) =
            (l * σ) ^ 2 * ∑ i : Fin p, (if u i = 0 then (0 : ℝ) else 1) := by
          intro u
          unfold Audit.A10232.zerosCost
          have : (Finset.univ.filter fun i : Fin p => u i ≠ 0).card =
              ∑ i : Fin p, if u i = 0 then (0 : ℕ) else 1 := by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun i _ => by by_cases hi : u i = 0 <;> simp [hi]
          rw [this]; push_cast
          have : l ^ 2 * σ ^ 2 = (l * σ) ^ 2 := by ring
          rw [this]
        rw [hheq, he2sq, he2sq, hz0, hz0, ortho_residual_eq X hXmul y, ortho_residual_eq X hXmul y]
        have hsum : ∑ j : Fin p, (((Xᵀ.mulVec y) j - Audit.A10232s58.hardThreshold (l * σ) ((Xᵀ.mulVec y) j)) ^ 2 +
            (l * σ) ^ 2 * if Audit.A10232s58.hardThreshold (l * σ) ((Xᵀ.mulVec y) j) = 0 then (0 : ℝ) else 1) ≤
            ∑ j : Fin p, (((Xᵀ.mulVec y) j - v j) ^ 2 +
            (l * σ) ^ 2 * if v j = 0 then (0 : ℝ) else 1) :=
          Finset.sum_le_sum fun j _ => hard_min_coord (l * σ) ((Xᵀ.mulVec y) j) (v j) hδ
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
        unfold Audit.A10232s58.hardThresholdVector
        linarith
      · constructor
        · intro j
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hXmul, Matrix.one_mulVec]
          dsimp only [Pi.sub_apply]
          rw [soft_eq (l * σ) _ hδ]
          exact soft_feasible_coord (l * σ) ((Xᵀ.mulVec y) j) hδ
        · intro v hv
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := hv j
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hXmul, Matrix.one_mulVec] at hj
          dsimp only [Pi.sub_apply] at hj ⊢
          rw [soft_eq (l * σ) _ hδ]
          exact soft_min_coord (l * σ) ((Xᵀ.mulVec y) j) (v j) hδ hj

end Sub.S10232s58
