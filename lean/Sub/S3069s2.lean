import Mathlib
import Audit.A3069
import Audit.A3069s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3069s2

-- The finite-partition and entropy calculation below is adapted from the
-- private lemmas in this repository's Audit.A3069 (Apache-2.0).
-- Only the auxiliary identities are used. The transport is proved below.
open Audit.A3069 MeasureTheory Filter Set
open scoped Classical BigOperators Topology NNReal ENNReal

private lemma logBoundFromRatio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log (a / b) ≥ a - b := by
  have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have h2 : Real.log (a / b) = -Real.log (b / a) := by
    rw [← Real.log_inv, inv_div]
  have h3 : a * Real.log (a / b) = -a * Real.log (b / a) := by rw [h2]; ring
  have h4 : a * (b / a - 1) = b - a := by field_simp
  nlinarith

private lemma logBoundPair {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (h1 : a₁ > 0 → b₁ > 0) (h2 : a₂ > 0 → b₂ > 0) :
    (a₁ + a₂) * Real.logb 2 ((a₁ + a₂) / (b₁ + b₂)) ≤
      a₁ * Real.logb 2 (a₁ / b₁) + a₂ * Real.logb 2 (a₂ / b₂) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb, ← mul_div_assoc]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hlog2.le
  rcases eq_or_lt_of_le ha₁ with rfl | ha₁_pos
  · simp only [zero_add, zero_mul]
    rcases eq_or_lt_of_le ha₂ with rfl | ha₂_pos
    · simp
    · have hb₂_pos : 0 < b₂ := h2 ha₂_pos
      apply mul_le_mul_of_nonneg_left _ ha₂_pos.le
      apply Real.log_le_log (div_pos ha₂_pos (add_pos_of_nonneg_of_pos hb₁ hb₂_pos))
      exact div_le_div_of_nonneg_left ha₂_pos.le hb₂_pos (le_add_of_nonneg_left hb₁)
  · rcases eq_or_lt_of_le ha₂ with rfl | ha₂_pos
    · simp only [add_zero, zero_mul]
      have hb₁_pos : 0 < b₁ := h1 ha₁_pos
      apply mul_le_mul_of_nonneg_left _ ha₁_pos.le
      apply Real.log_le_log (div_pos ha₁_pos (add_pos_of_pos_of_nonneg hb₁_pos hb₂))
      exact div_le_div_of_nonneg_left ha₁_pos.le hb₁_pos (le_add_of_nonneg_right hb₂)
    · have hb₁_pos : 0 < b₁ := h1 ha₁_pos
      have hb₂_pos : 0 < b₂ := h2 ha₂_pos
      have hab_pos : 0 < a₁ + a₂ := add_pos ha₁_pos ha₂_pos
      have hbb_pos : 0 < b₁ + b₂ := add_pos hb₁_pos hb₂_pos
      have t1 : a₁ * Real.log (a₁ / b₁) - a₁ * Real.log ((a₁ + a₂) / (b₁ + b₂))
          = a₁ * Real.log ((a₁ * (b₁ + b₂)) / (b₁ * (a₁ + a₂))) := by
        rw [← mul_sub, ← Real.log_div (div_pos ha₁_pos hb₁_pos).ne' (div_pos hab_pos hbb_pos).ne']
        congr 1; field_simp
      have t2 : a₂ * Real.log (a₂ / b₂) - a₂ * Real.log ((a₁ + a₂) / (b₁ + b₂))
          = a₂ * Real.log ((a₂ * (b₁ + b₂)) / (b₂ * (a₁ + a₂))) := by
        rw [← mul_sub, ← Real.log_div (div_pos ha₂_pos hb₂_pos).ne' (div_pos hab_pos hbb_pos).ne']
        congr 1; field_simp
      have g1 : a₁ * Real.log ((a₁ * (b₁ + b₂)) / (b₁ * (a₁ + a₂))) ≥
          a₁ - b₁ * (a₁ + a₂) / (b₁ + b₂) := by
        have hpos : 0 < b₁ * (a₁ + a₂) / (b₁ + b₂) := div_pos (mul_pos hb₁_pos hab_pos) hbb_pos
        have := logBoundFromRatio ha₁_pos hpos
        have heq : a₁ / (b₁ * (a₁ + a₂) / (b₁ + b₂)) = a₁ * (b₁ + b₂) / (b₁ * (a₁ + a₂)) := by
          field_simp
        rwa [heq] at this
      have g2 : a₂ * Real.log ((a₂ * (b₁ + b₂)) / (b₂ * (a₁ + a₂))) ≥
          a₂ - b₂ * (a₁ + a₂) / (b₁ + b₂) := by
        have hpos : 0 < b₂ * (a₁ + a₂) / (b₁ + b₂) := div_pos (mul_pos hb₂_pos hab_pos) hbb_pos
        have := logBoundFromRatio ha₂_pos hpos
        have heq : a₂ / (b₂ * (a₁ + a₂) / (b₁ + b₂)) = a₂ * (b₁ + b₂) / (b₂ * (a₁ + a₂)) := by
          field_simp
        rwa [heq] at this
      have hsum : (a₁ - b₁ * (a₁ + a₂) / (b₁ + b₂)) + (a₂ - b₂ * (a₁ + a₂) / (b₁ + b₂)) = 0 := by
        field_simp; ring
      linarith

private lemma logBoundOnFiniteSum {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, 0 < a i → 0 < b i) :
    (∑ i ∈ s, a i) * Real.logb 2 ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.logb 2 (a i / b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
    have ha_x : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hb_x : 0 ≤ b x := hb x (Finset.mem_insert_self x s)
    have ha_s : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hb_s : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have h1 : a x > 0 → b x > 0 := hab x (Finset.mem_insert_self x s)
    have h2 : ∑ i ∈ s, a i > 0 → ∑ i ∈ s, b i > 0 := by
      intro hpos
      have ⟨i, hi, hai⟩ : ∃ i ∈ s, 0 < a i := by
        by_contra h
        push Not at h
        have hle : ∑ i ∈ s, a i ≤ 0 := Finset.sum_nonpos h
        linarith
      exact lt_of_lt_of_le (hab i (Finset.mem_insert_of_mem hi) hai)
        (Finset.single_le_sum (fun j hj => hb j (Finset.mem_insert_of_mem hj)) hi)
    have htwo := logBoundPair ha_x ha_s hb_x hb_s h1 h2
    have hih := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
      (fun i hi => hab i (Finset.mem_insert_of_mem hi))
    linarith

private lemma massFiniteUnion {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : ι → Set Ω)
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (fun i j => Disjoint (s i) (s j))) :
    μ.real (⋃ i, s i) = ∑ i : ι, μ.real (s i) := by
  have h1 : μ (⋃ i, s i) = ∑ i : ι, μ (s i) := by
    rw [measure_iUnion hd hm, tsum_fintype]
  simp only [Measure.real, h1, ENNReal.toReal_sum (fun i _ => measure_ne_top μ (s i))]

private lemma massRestrictedUnion {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (t : Finset ι) (s : ι → Set Ω)
    (hm : ∀ i ∈ t, MeasurableSet (s i))
    (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (s i) (s j)) :
    μ.real (⋃ i ∈ t, s i) = ∑ i ∈ t, μ.real (s i) := by
  have h1 : μ (⋃ i ∈ t, s i) = ∑ i ∈ t, μ (s i) :=
    measure_biUnion_finset (fun i hi j hj hij => hd i hi j hj hij) hm
  simp only [Measure.real, h1, ENNReal.toReal_sum (fun i _ => measure_ne_top μ (s i))]

private lemma tableInfoNonneg {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xrv : Ω → X) (Yrv : Ω → Y)
    (hX : ∀ x, MeasurableSet {ω | Xrv ω = x})
    (hY : ∀ y, MeasurableSet {ω | Yrv ω = y}) :
    0 ≤ mutualInfoFin μ Xrv Yrv := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsumX : ∑ x : X, μ.real {ω | Xrv ω = x} = 1 := by
    rw [← massFiniteUnion μ (fun x => {ω | Xrv ω = x}) hX]
    · have : (⋃ x : X, {ω | Xrv ω = x}) = Set.univ := by ext ω; simp
      rw [this, probReal_univ]
    · intro x₁ x₂ hne
      rw [Set.disjoint_left]
      intro ω h1 h2; exact hne (h1.symm.trans h2)
  have hsumY : ∑ y : Y, μ.real {ω | Yrv ω = y} = 1 := by
    rw [← massFiniteUnion μ (fun y => {ω | Yrv ω = y}) hY]
    · have : (⋃ y : Y, {ω | Yrv ω = y}) = Set.univ := by ext ω; simp
      rw [this, probReal_univ]
    · intro y₁ y₂ hne
      rw [Set.disjoint_left]
      intro ω h1 h2; exact hne (h1.symm.trans h2)
  have hsumXY : ∑ x : X, ∑ y : Y, μ.real {ω | Xrv ω = x ∧ Yrv ω = y} = 1 := by
    rw [← Fintype.sum_prod_type']
    rw [← massFiniteUnion μ (fun p : X × Y => {ω | Xrv ω = p.1 ∧ Yrv ω = p.2})]
    · have : (⋃ p : X × Y, {ω | Xrv ω = p.1 ∧ Yrv ω = p.2}) = Set.univ := by
        ext ω; simp
      rw [this, probReal_univ]
    · intro p; exact (hX p.1).inter (hY p.2)
    · intro p₁ p₂ hne
      rw [Set.disjoint_left]
      intro ω ⟨h1, h2⟩ ⟨h3, h4⟩
      exact hne (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  have hineq := logBoundOnFiniteSum (Finset.univ : Finset (X × Y))
    (fun p => μ.real {ω | Xrv ω = p.1 ∧ Yrv ω = p.2})
    (fun p => μ.real {ω | Xrv ω = p.1} * μ.real {ω | Yrv ω = p.2})
    (fun _ _ => measureReal_nonneg)
    (fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
    (fun p _ hp => by
      have hx : 0 < μ.real {ω | Xrv ω = p.1} := lt_of_lt_of_le hp
        (measureReal_mono (fun _ h => h.1))
      have hy : 0 < μ.real {ω | Yrv ω = p.2} := lt_of_lt_of_le hp
        (measureReal_mono (fun _ h => h.2))
      exact mul_pos hx hy)
  have hprod : ∑ p : X × Y, μ.real {ω | Xrv ω = p.1} * μ.real {ω | Yrv ω = p.2} = 1 := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, hsumX, hsumY, one_mul]
  have hsumXY' : ∑ p : X × Y, μ.real {ω | Xrv ω = p.1 ∧ Yrv ω = p.2} = 1 := by
    rw [Fintype.sum_prod_type]; exact hsumXY
  rw [hsumXY', hprod, div_one, Real.logb_one, mul_zero] at hineq
  rw [Fintype.sum_prod_type] at hineq
  exact hineq

private lemma partitionInfoFormula {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xrv : Ω → X) (Yrv : Ω → Y)
    (hX : Measurable Xrv) (hY : Measurable Yrv) :
    mutualInfo μ Xrv Yrv = ENNReal.ofReal (mutualInfoFin μ Xrv Yrv) := by
  apply le_antisymm
  · refine iSup₂_le fun A B => ENNReal.ofReal_le_ofReal ?_

    unfold mutualInfoPart mutualInfoFin
    have hXset : ∀ x : X, MeasurableSet {ω | Xrv ω = x} := fun x => hX (MeasurableSet.singleton x)
    have hYset : ∀ y : Y, MeasurableSet {ω | Yrv ω = y} := fun y => hY (MeasurableSet.singleton y)
    have hA_eq : ∀ i : Fin A.card,
        μ.real (Xrv ⁻¹' A.parts i) = ∑ x ∈ Finset.univ.filter (fun x => x ∈ A.parts i),
          μ.real {ω | Xrv ω = x} := by
      intro i
      rw [← massRestrictedUnion μ (Finset.univ.filter (fun x => x ∈ A.parts i))
          (fun x => {ω | Xrv ω = x})]
      · congr 1; ext ω; simp
      · intro x _; exact hXset x
      · intro x₁ _ x₂ _ hne
        rw [Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
    have hB_eq : ∀ j : Fin B.card,
        μ.real (Yrv ⁻¹' B.parts j) = ∑ y ∈ Finset.univ.filter (fun y => y ∈ B.parts j),
          μ.real {ω | Yrv ω = y} := by
      intro j
      rw [← massRestrictedUnion μ (Finset.univ.filter (fun y => y ∈ B.parts j))
          (fun y => {ω | Yrv ω = y})]
      · congr 1; ext ω; simp
      · intro y _; exact hYset y
      · intro y₁ _ y₂ _ hne
        rw [Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
    have hAB_eq : ∀ (i : Fin A.card) (j : Fin B.card),
        μ.real (Xrv ⁻¹' A.parts i ∩ Yrv ⁻¹' B.parts j) =
          ∑ p ∈ (Finset.univ.filter (fun x => x ∈ A.parts i)) ×ˢ
                (Finset.univ.filter (fun y => y ∈ B.parts j)),
            μ.real {ω | Xrv ω = p.1 ∧ Yrv ω = p.2} := by
      intro i j
      rw [← massRestrictedUnion μ
          ((Finset.univ.filter (fun x => x ∈ A.parts i)) ×ˢ
           (Finset.univ.filter (fun y => y ∈ B.parts j)))
          (fun p => {ω | Xrv ω = p.1 ∧ Yrv ω = p.2})]
      · congr 1; ext ω; simp
      · intro p _; exact (hXset p.1).inter (hYset p.2)
      · intro p₁ _ p₂ _ hne
        rw [Set.disjoint_left]; intro ω ⟨h1, h2⟩ ⟨h3, h4⟩
        exact hne (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
    have hstep : ∀ (i : Fin A.card) (j : Fin B.card),
        let pxy := μ.real (Xrv ⁻¹' A.parts i ∩ Yrv ⁻¹' B.parts j)
        let px := μ.real (Xrv ⁻¹' A.parts i)
        let py := μ.real (Yrv ⁻¹' B.parts j)
        pxy * Real.logb 2 (pxy / (px * py)) ≤
          ∑ p ∈ (Finset.univ.filter (fun x => x ∈ A.parts i)) ×ˢ
                (Finset.univ.filter (fun y => y ∈ B.parts j)),
            let qxy := μ.real {ω | Xrv ω = p.1 ∧ Yrv ω = p.2}
            let qx := μ.real {ω | Xrv ω = p.1}
            let qy := μ.real {ω | Yrv ω = p.2}
            qxy * Real.logb 2 (qxy / (qx * qy)) := by
      intro i j
      dsimp only
      rw [hAB_eq i j, hA_eq i, hB_eq j, Finset.sum_mul_sum]
      set sA := Finset.univ.filter (fun x => x ∈ A.parts i)
      set sB := Finset.univ.filter (fun y => y ∈ B.parts j)
      have hprod_eq : ∑ x ∈ sA, ∑ y ∈ sB,
              μ.real {ω | Xrv ω = x} * μ.real {ω | Yrv ω = y} =
          ∑ p ∈ sA ×ˢ sB,
            μ.real {ω | Xrv ω = p.1} * μ.real {ω | Yrv ω = p.2} :=
        (Finset.sum_product sA sB (fun p : X × Y => μ.real {ω | Xrv ω = p.1} * μ.real {ω | Yrv ω = p.2})).symm
      rw [hprod_eq]
      exact logBoundOnFiniteSum (sA ×ˢ sB)
        (fun p => μ.real {ω | Xrv ω = p.1 ∧ Yrv ω = p.2})
        (fun p => μ.real {ω | Xrv ω = p.1} * μ.real {ω | Yrv ω = p.2})
        (fun _ _ => measureReal_nonneg)
        (fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
        (fun p _ hp => mul_pos (lt_of_lt_of_le hp (measureReal_mono (fun _ h => h.1)))
                               (lt_of_lt_of_le hp (measureReal_mono (fun _ h => h.2))))
    calc ∑ i : Fin A.card, ∑ j : Fin B.card,
          let pxy := μ.real (Xrv ⁻¹' A.parts i ∩ Yrv ⁻¹' B.parts j)
          let px := μ.real (Xrv ⁻¹' A.parts i)
          let py := μ.real (Yrv ⁻¹' B.parts j)
          pxy * Real.logb 2 (pxy / (px * py))
      _ ≤ ∑ i : Fin A.card, ∑ j : Fin B.card,
          ∑ p ∈ (Finset.univ.filter (fun x => x ∈ A.parts i)) ×ˢ
                (Finset.univ.filter (fun y => y ∈ B.parts j)),
            let qxy := μ.real {ω | Xrv ω = p.1 ∧ Yrv ω = p.2}
            let qx := μ.real {ω | Xrv ω = p.1}
            let qy := μ.real {ω | Yrv ω = p.2}
            qxy * Real.logb 2 (qxy / (qx * qy)) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hstep i j))
      _ = ∑ i : Fin A.card, ∑ x ∈ Finset.univ.filter (fun x => x ∈ A.parts i),
          ∑ j : Fin B.card, ∑ y ∈ Finset.univ.filter (fun y => y ∈ B.parts j),
            let qxy := μ.real {ω | Xrv ω = x ∧ Yrv ω = y}
            let qx := μ.real {ω | Xrv ω = x}
            let qy := μ.real {ω | Yrv ω = y}
            qxy * Real.logb 2 (qxy / (qx * qy)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          trans (∑ j : Fin B.card, ∑ x ∈ Finset.univ.filter (fun x => x ∈ A.parts i),
            ∑ y ∈ Finset.univ.filter (fun y => y ∈ B.parts j),
              let qxy := μ.real {ω | Xrv ω = x ∧ Yrv ω = y}
              let qx := μ.real {ω | Xrv ω = x}
              let qy := μ.real {ω | Yrv ω = y}
              qxy * Real.logb 2 (qxy / (qx * qy)))
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_product]
          · rw [Finset.sum_comm]
      _ = ∑ x : X, ∑ y : Y,
            let qxy := μ.real {ω | Xrv ω = x ∧ Yrv ω = y}
            let qx := μ.real {ω | Xrv ω = x}
            let qy := μ.real {ω | Yrv ω = y}
            qxy * Real.logb 2 (qxy / (qx * qy)) := by
          have hpartX : ∀ f : X → ℝ,
              ∑ i : Fin A.card, ∑ x ∈ Finset.univ.filter (fun x => x ∈ A.parts i), f x = ∑ x : X, f x := by
            intro f
            rw [← Finset.sum_biUnion]
            · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
              have hx : x ∈ (⋃ i, A.parts i) := by rw [A.cover]; trivial
              exact Set.mem_iUnion.mp hx
            · intro i _ j _ hij
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro x hxi hxj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
              exact Set.disjoint_left.mp (A.pairwise_disjoint hij) hxi hxj
          have hpartY : ∀ f : Y → ℝ,
              ∑ j : Fin B.card, ∑ y ∈ Finset.univ.filter (fun y => y ∈ B.parts j), f y = ∑ y : Y, f y := by
            intro f
            rw [← Finset.sum_biUnion]
            · congr 1; ext y; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
              have hy : y ∈ (⋃ j, B.parts j) := by rw [B.cover]; trivial
              exact Set.mem_iUnion.mp hy
            · intro i _ j _ hij
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro y hyi hyj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyi hyj
              exact Set.disjoint_left.mp (B.pairwise_disjoint hij) hyi hyj
          rw [hpartX]
          exact Finset.sum_congr rfl fun x _ => hpartY _
  · -- Lower bound: singleton partitions
    let eX := Fintype.equivFin X
    let eY := Fintype.equivFin Y
    let AX : FinMeasPartition X :=
      { card := Fintype.card X
        parts := fun i => {eX.symm i}
        measurable := fun _ => MeasurableSet.of_discrete
        pairwise_disjoint := fun i j hij => Set.disjoint_singleton.mpr (fun h => hij (eX.symm.injective h))
        cover := by ext x; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]; exact ⟨eX x, by simp⟩ }
    let BY : FinMeasPartition Y :=
      { card := Fintype.card Y
        parts := fun j => {eY.symm j}
        measurable := fun _ => MeasurableSet.of_discrete
        pairwise_disjoint := fun i j hij => Set.disjoint_singleton.mpr (fun h => hij (eY.symm.injective h))
        cover := by ext y; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]; exact ⟨eY y, by simp⟩ }
    refine le_iSup₂_of_le AX BY ?_
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    unfold mutualInfoFin mutualInfoPart
    rw [← Equiv.sum_comp eX.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp eY.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl

open Audit.A3069s2

private theorem marginalRows {Ω X Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → X) (g : Ω → Y)
    (hf : Measurable f) (hg : Measurable g) {n : ℕ} (e : Fin n ≃ Y) (x : X) :
    (∑ j, μ.real {w | f w = x ∧ g w = e j}) = μ.real {w | f w = x} := by
  have h := massFiniteUnion μ (fun j => {w | f w = x ∧ g w = e j})
    (fun j => (hf (MeasurableSet.singleton x)).inter (hg (MeasurableSet.singleton _))) (by
      intro i j ne
      exact Set.disjoint_left.mpr (fun w hi hj => ne (e.injective (hi.2.symm.trans hj.2))))
  rw [← h]
  congr 1
  ext w
  exact ⟨fun hw => by obtain ⟨_,hi⟩ := Set.mem_iUnion.mp hw; exact hi.1,
    fun hw => Set.mem_iUnion.mpr ⟨e.symm (g w),hw,(e.apply_symm_apply _).symm⟩⟩

private theorem tableMass {Ω X Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → X) (g : Ω → Y)
    (hf : Measurable f) (hg : Measurable g)
    {m n : ℕ} (u : Fin m ≃ X) (v : Fin n ≃ Y) :
    (∑ i, ∑ j, μ.real {w | f w = u i ∧ g w = v j}) = 1 := by
  simp only [marginalRows μ f g hf hg v]
  have h := massFiniteUnion μ (fun i => {w | f w = u i})
    (fun _ => hf (MeasurableSet.singleton _)) (by
      intro i j ne
      exact Set.disjoint_left.mpr (fun w hi hj => ne (u.injective (Eq.trans (Eq.symm hi) hj))))
  rw [← h,Set.eq_univ_of_forall (fun w =>
    Set.mem_iUnion.mpr ⟨u.symm (f w),(u.apply_symm_apply _).symm⟩),probReal_univ]

private theorem cell {m n : ℕ} (p : jointDist m n) (i : Fin m) (j : Fin n) :
    (if p.1 i j = 0 then 0 else p.1 i j *
      (Real.log (p.1 i j) - Real.log (margX p i) - Real.log (margY p j)) / Real.log 2) =
      p.1 i j * Real.logb 2 (p.1 i j / (margX p i * margY p j)) := by
  split
  next h => simp [h]
  next h =>
    have pos := lt_of_le_of_ne (p.2.1 i j) (Ne.symm h)
    have a : 0 < margX p i := pos.trans_le (Finset.single_le_sum
      (f:=p.1 i) (fun k _ => p.2.1 i k) (Finset.mem_univ j))
    have b : 0 < margY p j := pos.trans_le (Finset.single_le_sum
      (f:=fun k => p.1 k j) (fun k _ => p.2.1 k j) (Finset.mem_univ i))
    rw [Real.logb,Real.log_div h (mul_pos a b).ne', Real.log_mul a.ne' b.ne']
    ring

private theorem matchInfo {Ω X Y : Type} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → X) (g : Ω → Y)
    (hf : Measurable f) (hg : Measurable g)
    {m n : ℕ} (u : Fin m ≃ X) (v : Fin n ≃ Y) (p : jointDist m n)
    (law : ∀ i j, p.1 i j = μ.real {w | f w = u i ∧ g w = v j}) :
    mutualInfo μ f g = ENNReal.ofReal (mutualInformation p) ∧
    (mutualInfo μ f g).toReal = mutualInformation p := by
  have row (i) : margX p i = μ.real {w | f w = u i} := by
    unfold margX
    simp only [law,marginalRows μ f g hf hg v]
  have col (j) : margY p j = μ.real {w | g w = v j} := by
    rw [← marginalRows μ g f hg hf u (v j)]
    unfold margY
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [law,and_comm]
  have matchTable : mutualInformation p = mutualInfoFin μ f g := by
    unfold mutualInformation mutualInfoFin
    refine Fintype.sum_equiv u _ _ fun i => Fintype.sum_equiv v _ _ fun j => ?_
    rw [cell,row,col,law]
  rw [matchTable,partitionInfoFormula μ f g hf hg]
  exact ⟨rfl,ENNReal.toReal_ofReal (tableInfoNonneg μ f g
    (fun _ => hf (MeasurableSet.singleton _)) (fun _ => hg (MeasurableSet.singleton _)))⟩

private noncomputable def discrete {A : Type} [Fintype A] [MeasurableSpace A]
    (f : A → ℝ) : Measure A :=
  Measure.sum fun a => ENNReal.ofReal (f a) • Measure.dirac a

private theorem discreteAtom {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (f : A → ℝ) (a : A) :
    discrete f {a} = ENNReal.ofReal (f a) := by
  classical
  rw [discrete,Measure.sum_apply_of_countable,tsum_fintype,Finset.sum_eq_single a]
  · simp
  · intro x _ h
    simp [Measure.dirac_apply,h]
  · simp

private theorem discreteProb {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : A → ℝ} (pos : ∀ a, 0 ≤ f a) (total : ∑ a, f a = 1) :
    IsProbabilityMeasure (discrete f) := by
  constructor
  rw [discrete,Measure.sum_apply_of_countable,tsum_fintype]
  calc
    _ = ∑ a, ENNReal.ofReal (f a) := by
      apply Finset.sum_congr rfl
      intro _ _
      simp
    _ = 1 := by rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => pos x),total,ENNReal.ofReal_one]

private theorem toTables (H : Audit.A3069.claim_2) : Audit.A3069s2.claim_1 := by
  intro m n p q conv
  let r : Option ℕ → jointDist m n := fun i => i.elim q p
  let A := Fin m × Fin n
  let d : Option ℕ → Measure A := fun t => discrete (fun ij : A => (r t).1 ij.1 ij.2)
  haveI (t : Option ℕ) : IsProbabilityMeasure (d t) := by
    apply discreteProb (fun a : A => (r t).2.1 a.1 a.2)
    rw [Fintype.sum_prod_type]
    exact (r t).2.2
  let μ := Measure.infinitePi d
  let x := fun (t : Option ℕ) (z : Option ℕ → A) => (z t).1
  let y := fun (t : Option ℕ) (z : Option ℕ → A) => (z t).2
  have mx (t) : Measurable (x t) := (measurable_pi_apply t).fst
  have my (t) : Measurable (y t) := (measurable_pi_apply t).snd
  have law (t) (i : Fin m) (j : Fin n) :
      (r t).1 i j = μ.real {z | x t z = i ∧ y t z = j} := by
    have eq : {z | x t z = i ∧ y t z = j} = (Function.eval t : (Option ℕ → A) → A) ⁻¹' {(i,j)} := by
      ext z
      change ((z t).1 = i ∧ (z t).2 = j) ↔ z t = (i,j)
      rw [Prod.ext_iff]
    rw [eq,(measurePreserving_eval_infinitePi d t).measureReal_preimage
      (MeasurableSet.singleton (i,j)).nullMeasurableSet]
    unfold d
    rw [measureReal_def,discreteAtom,ENNReal.toReal_ofReal ((r t).2.1 i j)]
  have info (t) := matchInfo μ (x t) (y t) (mx t) (my t)
    (Equiv.refl _) (Equiv.refl _) (r t) (law t)
  have lim := H μ (fun i => x (some i)) (fun i => y (some i)) (x none) (y none)
    (fun i => mx _) (fun i => my _) (mx none) (my none) (by
      intro a b
      simp only [← law]
      exact conv a b)
  have finite : mutualInfo μ (x none) (y none) ≠ ⊤ := by
    rw [(info none).1]
    exact ENNReal.ofReal_ne_top
  have goal := (ENNReal.tendsto_toReal finite).comp lim
  simp only [Function.comp_def,(info _).2] at goal
  exact goal

private theorem toVariables (H : Audit.A3069s2.claim_1) : Audit.A3069.claim_2 := by
  intro Ω X Y _ _ _ _ _ _ _ μ _ f g f₀ g₀ hf hg hf₀ hg₀ conv
  let u := (Fintype.equivFin X).symm
  let v := (Fintype.equivFin Y).symm
  let table (a : Ω → X) (b : Ω → Y) (ha : Measurable a) (hb : Measurable b) :
      jointDist (Fintype.card X) (Fintype.card Y) :=
    ⟨fun i j => μ.real {w | a w = u i ∧ b w = v j},
      fun _ _ => measureReal_nonneg,tableMass μ a b ha hb u v⟩
  let p := fun n => table (f n) (g n) (hf n) (hg n)
  let q := table f₀ g₀ hf₀ hg₀
  have h := H _ _ p q fun i j => conv (u i) (v j)
  have eq (n) := (matchInfo μ (f n) (g n) (hf n) (hg n) u v (p n) (by intros; rfl)).1
  have eq₀ := (matchInfo μ f₀ g₀ hf₀ hg₀ u v q (by intros; rfl)).1
  simp only [eq,eq₀]
  exact (ENNReal.continuous_ofReal.tendsto _).comp h

theorem solution : Audit.A3069.claim_2 ↔ Audit.A3069s2.claim_1 := by
  constructor
  · exact fun h => toTables h
  · exact fun h => toVariables h

end Sub.S3069s2
