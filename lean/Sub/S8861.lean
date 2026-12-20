import Mathlib
import Audit.A3847

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8861

-- AUTO-BUNDLED BY scripts/lean_bundle.py (chunks=3, max_chunk=698, total_lines=1468)

-- === MODULE: M00_Tower.lean ===
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology Cardinal

noncomputable def lam01 : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

instance lam01_isProb : IsProbabilityMeasure lam01 where
  measure_univ := by
    simp [lam01, Real.volume_Icc]

noncomputable def addNSet : Set Cardinal.{0} :=
  {κ : Cardinal.{0} | ∃ A : Set (Set ℝ),
    Cardinal.mk A = κ ∧ (∀ s ∈ A, lam01 s = 0) ∧ lam01 (⋃₀ A) ≠ 0}

lemma addNSet_nonempty : addNSet.Nonempty := by
  refine ⟨Cardinal.mk (Set.range (fun x : ℝ => ({x} : Set ℝ))), ?_⟩
  refine ⟨Set.range (fun x : ℝ => ({x} : Set ℝ)), rfl, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
  · have hu : ⋃₀ Set.range (fun x : ℝ => ({x} : Set ℝ)) = Set.univ := by
      ext y; simp
    rw [hu, measure_univ]
    exact one_ne_zero

noncomputable def addN : Cardinal.{0} := sInf addNSet

lemma addN_mem : addN ∈ addNSet := csInf_mem addNSet_nonempty

lemma lam01_iUnion_eq_zero {ι : Type} {f : ι → Set ℝ}
    (hcard : Cardinal.mk ι < addN) (hnull : ∀ i, lam01 (f i) = 0) :
    lam01 (⋃ i, f i) = 0 := by
  by_contra hne
  have hmem : Cardinal.mk (Set.range f) ∈ addNSet := by
    refine ⟨Set.range f, rfl, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact hnull i
    · simpa [Set.sUnion_range] using hne
  have hle : addN ≤ Cardinal.mk (Set.range f) := csInf_le (OrderBot.bddBelow _) hmem
  exact not_lt_of_ge hle (lt_of_le_of_lt Cardinal.mk_range_le hcard)

lemma exists_null_tower :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (I : Type) (_ : LinearOrder I) (C : I → Set ℝ),
      (∀ i, MeasurableSet (C i)) ∧
      Monotone C ∧
      (∀ i, μ (C i) = 0) ∧
      μ (⋃ i, C i) = 1 ∧
      (∃ _i₀ : I, True) := by
  classical
  obtain ⟨A₀, hA₀_card, hA₀_null, hA₀_ne⟩ := addN_mem
  let I := addN.ord.ToType
  have hI_card : Cardinal.mk I = addN := Cardinal.mk_ord_toType addN
  have hI_ord : Ordinal.type (· < · : I → I → Prop) = addN.ord := by
    simp [I]
  have hA₀_eq : Cardinal.mk I = Cardinal.mk A₀ := hI_card.trans hA₀_card.symm
  obtain ⟨eA⟩ := Cardinal.eq.mp hA₀_eq
  have hIio_lt : ∀ a : I, Cardinal.mk (Set.Iio a) < addN := by
    intro a
    have hlt := Cardinal.mk_Iio_lt a (by rw [hI_card]; exact hI_ord.symm)
    rwa [hI_card] at hlt
  let C : I → Set ℝ := WellFoundedLT.fix (fun a rec =>
    toMeasurable lam01 ((eA a).1 ∪ ⋃ b : Set.Iio a, rec b.1 b.2))
  have hC_eq : ∀ a : I,
      C a = toMeasurable lam01 ((eA a).1 ∪ ⋃ b : Set.Iio a, C b.1) := by
    intro a
    exact WellFoundedLT.fix_eq _ a
  have hC_meas : ∀ a : I, MeasurableSet (C a) := by
    intro a
    rw [hC_eq a]
    exact measurableSet_toMeasurable _ _
  have hC_sub_A : ∀ a : I, (eA a).1 ⊆ C a := by
    intro a
    rw [hC_eq a]
    exact subset_union_left.trans (subset_toMeasurable _ _)
  have hC_mono : Monotone C := by
    intro b a hba
    rcases eq_or_lt_of_le hba with rfl | hlt
    · exact Subset.rfl
    · rw [hC_eq a]
      refine Subset.trans ?_ (subset_toMeasurable _ _)
      exact (subset_iUnion (fun x : Set.Iio a => C x.1) ⟨b, hlt⟩).trans subset_union_right
  have hC_null : ∀ a : I, lam01 (C a) = 0 := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      rw [hC_eq a, measure_toMeasurable]
      refine measure_union_null (hA₀_null (eA a).1 (eA a).2) ?_
      exact lam01_iUnion_eq_zero (hIio_lt a) (fun b => ih b.1 b.2)
  let Y : Set ℝ := ⋃ a : I, C a
  let G : Set ℝ := toMeasurable lam01 Y
  let c : ENNReal := lam01 G
  have hY_pos : 0 < lam01 Y := by
    have hsub : ⋃₀ A₀ ⊆ Y := by
      intro x hx
      rcases hx with ⟨s, hs, hxs⟩
      refine mem_iUnion.mpr ⟨eA.symm ⟨s, hs⟩, hC_sub_A _ ?_⟩
      simpa using hxs
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hA₀_ne) (measure_mono hsub)
  have hc_eq_Y : c = lam01 Y := measure_toMeasurable Y
  have hc_ne_zero : c ≠ 0 := by rw [hc_eq_Y]; exact hY_pos.ne'
  have hc_ne_top : c ≠ ⊤ := by
    have : c ≤ 1 := (measure_mono (subset_univ G)).trans (by simp)
    exact (lt_of_le_of_lt this ENNReal.one_lt_top).ne
  let μ : Measure ℝ := c⁻¹ • lam01.restrict G
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ, c, ENNReal.inv_mul_cancel hc_ne_zero hc_ne_top]
  have hμ_C : ∀ a : I, μ (C a) = 0 := by
    intro a
    simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply (hC_meas a)]
    have h0 : lam01 (C a ∩ G) = 0 :=
      le_antisymm ((measure_mono inter_subset_left).trans_eq (hC_null a)) bot_le
    simp [h0]
  have hμ_Y : μ Y = 1 := by
    have hμ_le : μ Y ≤ 1 := (measure_mono (subset_univ Y)).trans_eq measure_univ
    have hμ_ge : 1 ≤ μ Y := by
      simp only [μ, smul_apply, smul_eq_mul]
      have heq1 : c⁻¹ * lam01.restrict G Y = 1 := by
        rw [Measure.restrict_apply' (measurableSet_toMeasurable lam01 Y),
          inter_eq_left.mpr (subset_toMeasurable lam01 Y), ← hc_eq_Y,
          ENNReal.inv_mul_cancel hc_ne_zero hc_ne_top]
      exact heq1.symm.le
    exact le_antisymm hμ_le hμ_ge
  have hI_ne : ∃ i₀ : I, True := by
    have hne : Nonempty I := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h0 : lam01 Y = 0 := by simp [Y]
      exact hY_pos.ne' h0
    exact ⟨Classical.choice hne, trivial⟩
  exact ⟨μ, hμ_prob, I, inferInstance, C, hC_meas, hC_mono, hμ_C, hμ_Y, hI_ne⟩

def consNat (a : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | k + 1 => z k

lemma measurable_consNat :
    Measurable (fun p : ℝ × (ℕ → ℝ) => consNat p.1 p.2) := by
  refine measurable_pi_iff.mpr fun k => ?_
  cases k with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

lemma measurePreserving_consNat (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : ℝ × (ℕ → ℝ) => consNat p.1 p.2)
      (μ.prod (Measure.infinitePi (fun _ : ℕ => μ)))
      (Measure.infinitePi (fun _ : ℕ => μ)) := by
  classical
  refine ⟨measurable_consNat, ?_⟩
  refine Measure.eq_infinitePi (fun _ : ℕ => μ) (fun s t ht => ?_)
  rw [Measure.map_apply measurable_consNat (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  let s' : Finset ℕ := s.preimage Nat.succ (Nat.succ_injective.injOn)
  have hpre : (fun p : ℝ × (ℕ → ℝ) => consNat p.1 p.2) ⁻¹' Set.pi (s : Set ℕ) t =
      (if (0 : ℕ) ∈ s then t 0 else Set.univ) ×ˢ Set.pi (s' : Set ℕ) (fun k => t (k + 1)) := by
    ext ⟨a, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, s', Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun k hk => h (k + 1) hk⟩
      split_ifs with h0
      · exact h 0 h0
      · exact Set.mem_univ _
    · rintro ⟨h0, hs⟩ k hk
      cases k with
      | zero =>
        rw [ite_eq_left hk] at h0
        exact h0
      | succ k => exact hs k hk
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi (fun _ : ℕ => μ) (fun k _ => ht (k + 1))]
  have hprod : ∏ k ∈ s', μ (t (k + 1)) = ∏ i ∈ s.erase 0, μ (t i) := by
    refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k, (Finset.mem_preimage (f := Nat.succ)).mp hk⟩
    · intro k₁ _ k₂ _ h; exact Nat.succ.inj h
    · intro i hi
      rcases Finset.mem_erase.mp hi with ⟨hne, hmem⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      exact ⟨k, Finset.mem_preimage.mpr hmem, rfl⟩
    · intro k _; rfl
  rw [hprod]
  by_cases h0 : (0 : ℕ) ∈ s
  · simp [h0, Finset.mul_prod_erase s (fun i => μ (t i)) h0]
  · simp [h0]

def glueNat (n : ℕ) (x : Fin n → ℝ) (z : ℕ → ℝ) : ℕ → ℝ :=
  fun k => if h : k < n then x ⟨k, h⟩ else z (k - n)

lemma measurable_glueNat (n : ℕ) (x : Fin n → ℝ) :
    Measurable (glueNat n x) := by
  refine measurable_pi_iff.mpr fun k => ?_
  by_cases h : k < n
  · simp [glueNat, h, measurable_const]
  · simp [glueNat, h, measurable_pi_apply]

lemma glueNat_succ (n : ℕ) (x : Fin n → ℝ) (a : ℝ) (z : ℕ → ℝ) :
    glueNat (n + 1) (Fin.snoc x a) z = glueNat n x (consNat a z) := by
  funext k
  unfold glueNat
  by_cases hk : k < n
  · have hk' : k < n + 1 := Nat.lt_succ_of_lt hk
    simp [hk, hk', Fin.snoc]
  · by_cases heq : k = n
    · subst heq
      simp [consNat, Fin.snoc]
    · have hk' : ¬ k < n + 1 := by omega
      have hsub : k - n = (k - (n + 1)) + 1 := by omega
      simp [hk, hk', hsub, consNat]

lemma full_outer_pi (μ : Measure ℝ) [IsProbabilityMeasure μ] (Y : Set ℝ)
    (hY : μ Y = 1) (B : Set (ℕ → ℝ))
    (hsub : ∀ ω : ℕ → ℝ, (∀ i, ω i ∈ Y) → ω ∈ B) :
    Measure.infinitePi (fun _ : ℕ => μ) B = 1 := by
  let P0 := Measure.infinitePi (fun _ : ℕ => μ)
  let B₀ := toMeasurable P0 B
  have hB₀_meas : MeasurableSet B₀ := measurableSet_toMeasurable P0 B
  have hB₀_eq : P0 B₀ = P0 B := measure_toMeasurable B
  suffices hzero : P0 B₀ᶜ = 0 by
    rw [← hB₀_eq]
    exact (prob_compl_eq_zero_iff hB₀_meas).mp hzero
  by_contra hne
  have hpos : 0 < P0 B₀ᶜ := pos_iff_ne_zero.mpr hne
  obtain ⟨K, hKB, hK_comp, hK_pos⟩ :=
    hB₀_meas.compl.exists_lt_isCompact_of_ne_top (measure_ne_top P0 B₀ᶜ) (r := 0) hpos
  have hstep : ∀ (n : ℕ) (x : Fin n → ℝ), 0 < P0 (glueNat n x ⁻¹' K) →
      ∃ a ∈ Y, 0 < P0 (glueNat (n + 1) (Fin.snoc x a) ⁻¹' K) := by
    intro n x hx
    let S : Set (ℕ → ℝ) := glueNat n x ⁻¹' K
    have hS_meas : MeasurableSet S := hK_comp.isClosed.measurableSet.preimage (measurable_glueNat n x)
    have hpre_meas : MeasurableSet ((fun p : ℝ × (ℕ → ℝ) => consNat p.1 p.2) ⁻¹' S) :=
      hS_meas.preimage measurable_consNat
    have hprod_eq : (μ.prod P0) ((fun p : ℝ × (ℕ → ℝ) => consNat p.1 p.2) ⁻¹' S) = P0 S :=
      (measurePreserving_consNat μ).measure_preimage hS_meas.nullMeasurableSet
    rw [Measure.prod_apply hpre_meas] at hprod_eq
    have hf_meas : Measurable (fun a : ℝ => P0 (Prod.mk a ⁻¹' ((fun p : ℝ × (ℕ → ℝ) => consNat p.1 p.2) ⁻¹' S))) :=
      measurable_measure_prodMk_left hpre_meas
    let E : Set ℝ := {a : ℝ | 0 < P0 ((consNat a) ⁻¹' S)}
    have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hf_meas
    have hμE_ne : μ E ≠ 0 := by
      intro h0
      have hae : (fun a : ℝ => P0 ((consNat a) ⁻¹' S)) =ᵐ[μ] (fun _ => 0) := by
        refine ae_iff.mpr ?_
        have : {a | ¬ P0 (consNat a ⁻¹' S) = 0} = E := by
          ext a; simp [E, pos_iff_ne_zero]
        simpa [this] using h0
      have hint0 : ∫⁻ a, P0 ((consNat a) ⁻¹' S) ∂μ = 0 := by
        rw [lintegral_congr_ae hae, lintegral_zero]
      exact hx.ne' (hprod_eq.symm.trans hint0)
    have hYE : (Y ∩ E).Nonempty := by
      by_contra hempty
      have hsubE : Y ⊆ Eᶜ := by
        intro a ha haE
        exact hempty ⟨a, ha, haE⟩
      have h1 : 1 ≤ μ Eᶜ := hY.symm.trans_le (measure_mono hsubE)
      have h0 : μ E = 0 := by
        have := measure_add_measure_compl (μ := μ) hE_meas
        rw [measure_univ] at this
        have hc1 : μ Eᶜ = 1 := le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ) h1
        rw [hc1] at this
        have hsum : μ E + 1 = 0 + 1 := by simpa using this
        exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp hsum
      exact hμE_ne h0
    obtain ⟨a, haY, haE⟩ := hYE
    refine ⟨a, haY, ?_⟩
    have : glueNat (n + 1) (Fin.snoc x a) ⁻¹' K = (consNat a) ⁻¹' S := by
      ext z; simp [S, glueNat_succ]
    rw [this]
    exact haE
  let PState (n : ℕ) := {x : Fin n → ℝ // (∀ i, x i ∈ Y) ∧ 0 < P0 (glueNat n x ⁻¹' K)}
  let pref : ∀ n : ℕ, PState n := Nat.rec
    ⟨Fin.elim0, ⟨fun i => Fin.elim0 i, by
      have : glueNat 0 Fin.elim0 = id := by funext k; unfold glueNat; simp
      simpa [this] using hK_pos⟩⟩
    (fun n st =>
      let h := hstep n st.1 st.2.2
      let a := Classical.choose h
      have ha := Classical.choose_spec h
      ⟨Fin.snoc st.1 a, ⟨by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa using ha.1
        · intro j; simpa using st.2.1 j, ha.2⟩⟩)
  have hpref_compat : ∀ (n : ℕ) (i : Fin n),
      (pref (n + 1)).1 i.castSucc = (pref n).1 i := by
    intro n i
    simp [pref, Fin.snoc_castSucc]
  have hpref_compat_le : ∀ (n m : ℕ) (h : n ≤ m) (i : Fin n),
      (pref m).1 ⟨i.1, lt_of_lt_of_le i.2 h⟩ = (pref n).1 i := by
    intro n m h
    induction h with
    | refl => intro i; rfl
    | @step m hnm ih =>
      intro i
      exact (hpref_compat m ⟨i.1, lt_of_lt_of_le i.2 hnm⟩).trans (ih i)
  let xseq : ℕ → ℝ := fun i => (pref (i + 1)).1 ⟨i, Nat.lt_succ_self i⟩
  have hxY : ∀ i, xseq i ∈ Y := fun i => (pref (i + 1)).2.1 _
  have hseq_mem : ∀ n, ∃ ω ∈ K, ∀ i < n, ω i = xseq i := by
    intro n
    have hne_pre : (glueNat n (pref n).1 ⁻¹' K).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have := (pref n).2.2
      simp [hempty] at this
    obtain ⟨z, hz⟩ := hne_pre
    refine ⟨glueNat n (pref n).1 z, hz, fun i hi => ?_⟩
    simp only [glueNat, dite_eq_left hi]
    exact hpref_compat_le (i + 1) n hi ⟨i, Nat.lt_succ_self i⟩
  choose ωseq hωK hωeq using hseq_mem
  have htend : Tendsto ωseq atTop (nhds xseq) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine tendsto_atTop_of_eventually_const (i₀ := i + 1) fun n hn => ?_
    exact hωeq n i hn
  have hxK : xseq ∈ K := hK_comp.isClosed.mem_of_tendsto htend (.of_forall hωK)
  have hxB : xseq ∈ B₀ := subset_toMeasurable P0 B (hsub xseq hxY)
  exact (hKB hxK) hxB

-- === MODULE: M01_Approx.lean ===
open scoped ENNReal NNReal BigOperators Topology
open Audit.A3847

noncomputable def stepFun (k : ℕ) (a : Fin (k + 1) → ℝ) (c : Fin k → ℝ)
    (x : Fin 1 → ℝ) : ℝ :=
  ∑ j : Fin k, (Set.Ico (a j.castSucc) (a j.succ)).indicator (fun _ => c j) (x 0)

lemma measurable_stepFun (k : ℕ) (a : Fin (k + 1) → ℝ) (c : Fin k → ℝ) :
    Measurable (stepFun k a c) := by
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_const.indicator measurableSet_Ico).comp (measurable_pi_apply 0)

lemma abs_stepFun_le (k : ℕ) (a : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (M : ℝ)
    (ha : Monotone a) (hc : ∀ j, |c j| ≤ M) (hM : 0 ≤ M) (x : Fin 1 → ℝ) :
    |stepFun k a c x| ≤ M := by
  unfold stepFun
  by_cases h : ∃ j : Fin k, x 0 ∈ Set.Ico (a j.castSucc) (a j.succ)
  · obtain ⟨j₀, hj₀⟩ := h
    have hsum : ∑ j : Fin k, (Set.Ico (a j.castSucc) (a j.succ)).indicator (fun _ => c j) (x 0) = c j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hne
        refine Set.indicator_of_notMem (fun hj => hne ?_) _
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have : a j.succ ≤ a j₀.castSucc := ha (Nat.succ_le_of_lt hlt)
          linarith [hj.2, hj₀.1]
        · have : a j₀.succ ≤ a j.castSucc := ha (Nat.succ_le_of_lt hgt)
          linarith [hj₀.2, hj.1]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hsum]
    exact hc j₀
  · push Not at h
    have hsum : ∑ j : Fin k, (Set.Ico (a j.castSucc) (a j.succ)).indicator (fun _ => c j) (x 0) = 0 :=
      Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (h j) _
    simpa [hsum] using hM

def HCls (k : ℕ) (M : ℝ) : Set ((Fin 1 → ℝ) → ℝ) :=
  {g | ∃ (a : Fin (k + 1) → ℝ) (c : Fin k → ℝ),
    Monotone a ∧ (∀ j, |c j| ≤ M) ∧ g = stepFun k a c}

lemma HCls_mono' {k₁ k₂ : ℕ} {M₁ M₂ : ℝ} (hk : k₁ ≤ k₂) (hM₁ : 0 ≤ M₁) (hM : M₁ ≤ M₂) :
    HCls k₁ M₁ ⊆ HCls k₂ M₂ := by
  rintro g ⟨a, c, ha, hc, rfl⟩
  let a' : Fin (k₂ + 1) → ℝ := fun i =>
    if h : i.1 < k₁ + 1 then a ⟨i.1, h⟩ else a ⟨k₁, Nat.lt_succ_self k₁⟩
  let c' : Fin k₂ → ℝ := fun j =>
    if h : j.1 < k₁ then c ⟨j.1, h⟩ else 0
  refine ⟨a', c', ?_, ?_, ?_⟩
  · intro i₁ i₂ hle
    dsimp only [a']
    split_ifs with h₁ h₂ h₂
    · exact ha hle
    · exact ha (Nat.le_of_lt_succ h₁)
    · omega
    · exact le_rfl
  · intro j
    dsimp only [c']
    split_ifs with hj
    · exact (hc ⟨j.1, hj⟩).trans hM
    · simp; linarith
  · funext x
    unfold stepFun
    symm
    let S : Finset (Fin k₂) := Finset.univ.filter (fun j : Fin k₂ => j.1 < k₁)
    have hsum_eq : ∑ j : Fin k₂, (Set.Ico (a' j.castSucc) (a' j.succ)).indicator (fun _ => c' j) (x 0) =
        ∑ j ∈ S, (Set.Ico (a' j.castSucc) (a' j.succ)).indicator (fun _ => c' j) (x 0) := by
      refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
      intro j _ hj
      have hge : ¬ j.1 < k₁ := by simpa [S] using hj
      have h0 : c' j = 0 := by simp [c', hge]
      simp [h0]
    rw [hsum_eq]
    refine Finset.sum_bij (fun (j : Fin k₂) (hj : j ∈ S) => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k₁))
      ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _
      refine ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro j hj
      have hj' : j.1 < k₁ := (Finset.mem_filter.mp hj).2
      have h1 : j.1 ≤ k₁ := Nat.le_of_lt hj'
      simp [a', c', hj', h1]

lemma exists_finset_Ico_approx (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {E : Set ℝ} (hE : MeasurableSet E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Finset (ℝ × ℝ)),
      ν (symmDiff E (⋃ p ∈ F, Set.Ico p.1 p.2)) < ENNReal.ofReal δ := by
  classical
  have hδ2 : 0 < δ / 2 := half_pos hδ
  obtain ⟨U, hU_open, hEU⟩ :=
    hE.exists_isOpen_symmDiff_lt (μ := ν) (measure_ne_top ν E) (ENNReal.ofReal_pos.mpr hδ2).ne'
  let P : ℕ → ℝ × ℝ := fun i =>
    let q := (Encodable.decode (α := ℚ × ℚ × ℕ) i)
    match q with
    | none => (0, 0)
    | some (a, b, m) =>
      if Set.Ioo (a : ℝ) (b : ℝ) ⊆ U then
        ((a : ℝ) + 1 / ((m : ℝ) + 1), (b : ℝ))
      else (0, 0)
  let seq : ℕ → Set ℝ := fun n => ⋃ i ∈ Finset.range n, Set.Ico (P i).1 (P i).2
  have hseq_mono : Monotone seq := by
    intro n₁ n₂ hle x hx
    rcases mem_iUnion₂.mp hx with ⟨i, hi, hx'⟩
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hle), hx'⟩
  have hseq_union : (⋃ n : ℕ, seq n) = U := by
    ext x
    constructor
    · intro hx
      rcases mem_iUnion.mp hx with ⟨n, hn⟩
      rcases mem_iUnion₂.mp hn with ⟨i, _, hi⟩
      dsimp only [P] at hi
      cases hd : Encodable.decode (α := ℚ × ℚ × ℕ) i with
      | none => simp [hd] at hi
      | some triple =>
        rcases triple with ⟨a, b, m⟩
        simp only [hd] at hi
        split_ifs at hi with hsub
        · refine hsub ⟨?_, hi.2⟩
          have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith [hi.1]
        · simp at hi
    · intro hxU
      obtain ⟨s, hs, hxs, hsu⟩ := Real.isTopologicalBasis_Ioo_rat.mem_nhds_iff.mp (hU_open.mem_nhds hxU)
      simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
      rcases hs with ⟨a, b, _, rfl⟩
      have hpos : 0 < x - (a : ℝ) := sub_pos.mpr hxs.1
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      let i := Encodable.encode (a, b, m)
      refine mem_iUnion.mpr ⟨i + 1, mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), ?_⟩⟩
      have hd : Encodable.decode (α := ℚ × ℚ × ℕ) i = some (a, b, m) := Encodable.encodek _
      simp only [P, hd, ite_eq_left hsu, mem_Ico]
      exact ⟨by linarith, hxs.2⟩
  have htend : Tendsto (fun n => ν (seq n)) atTop (nhds (ν U)) := by
    rw [← hseq_union]
    exact tendsto_measure_iUnion_atTop hseq_mono
  by_cases hU0 : ν U = 0
  · refine ⟨∅, ?_⟩
    have hV : (⋃ p ∈ (∅ : Finset (ℝ × ℝ)), Set.Ico p.1 p.2) = ∅ := by simp
    rw [hV, show symmDiff E ∅ = E by ext x; simp [Set.mem_symmDiff]]
    have hle : ν E ≤ ν (symmDiff E U) + ν U := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro x hx
      by_cases hxU : x ∈ U
      · exact Or.inr hxU
      · exact Or.inl (Or.inl ⟨hx, hxU⟩)
    calc ν E ≤ ν (symmDiff E U) + ν U := hle
      _ = ν (symmDiff E U) := by simp [hU0]
      _ < ENNReal.ofReal (δ / 2) := by rw [symmDiff_comm]; exact hEU.2
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)
  · have hlt : ν U - ENNReal.ofReal (δ / 2) < ν U :=
      ENNReal.sub_lt_self (measure_ne_top ν U) hU0 (ENNReal.ofReal_pos.mpr hδ2).ne'
    obtain ⟨n, hn⟩ := (htend.eventually (lt_mem_nhds hlt)).exists
    let F : Finset (ℝ × ℝ) := (Finset.range n).image P
    refine ⟨F, ?_⟩
    have hV_eq : (⋃ p ∈ F, Set.Ico p.1 p.2) = seq n := by
      ext x; simp [F, seq]
    rw [hV_eq]
    have hV_sub : seq n ⊆ U := by
      rw [← hseq_union]; exact subset_iUnion seq n
    have hV_meas : MeasurableSet (seq n) :=
      Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Ico)
    have hUV_lt : ν (symmDiff U (seq n)) < ENNReal.ofReal (δ / 2) := by
      have hsd : symmDiff U (seq n) = U \ seq n := by
        ext x; simp only [Set.mem_symmDiff, Set.mem_sdiff]
        constructor
        · rintro (h | h)
          · exact h
          · exact absurd (hV_sub h.1) h.2
        · intro h; exact Or.inl h
      rw [hsd, measure_sdiff hV_sub hV_meas.nullMeasurableSet (measure_ne_top ν _)]
      exact ENNReal.sub_lt_of_sub_lt (measure_mono hV_sub) (Or.inl (measure_ne_top ν _)) hn
    have htri : ν (symmDiff E (seq n)) ≤ ν (symmDiff E U) + ν (symmDiff U (seq n)) :=
      (measure_mono (symmDiff_triangle E U (seq n))).trans (measure_union_le _ _)
    calc ν (symmDiff E (seq n))
      _ ≤ ν (symmDiff E U) + ν (symmDiff U (seq n)) := htri
      _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
          ENNReal.add_lt_add (by rw [symmDiff_comm]; exact hEU.2) hUV_lt
      _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add hδ2.le hδ2.le]; ring_nf

lemma exists_stepFun_approx (μ : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure μ]
    (f : (Fin 1 → ℝ) → ℝ) (hf : Integrable f μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (M : ℝ), 0 ≤ M ∧ ∃ g ∈ HCls k M, ∫ x, |g x - f x| ∂μ < ε := by
  classical
  let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let ν : Measure ℝ := μ.map e1
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff e1.measurable.aemeasurable).mpr inferInstance
  let f' : ℝ → ℝ := fun t => f (e1.symm t)
  have hf'_int : Integrable f' ν := by
    have hcomp : f' ∘ e1 = f := funext fun x => by simp [f']
    exact (integrable_map_equiv e1 f').mpr (by rwa [hcomp])
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨s, hs_lt, _⟩ := (memLp_one_iff_integrable.mpr hf'_int).exists_simpleFunc_eLpNorm_sub_lt
    (p := 1) ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hε2).ne'
  have hs_int_lt : ∫ t, |s t - f' t| ∂ν < ε / 2 := by
    have hsub_int : Integrable (fun t => f' t - s t) ν :=
      hf'_int.sub (SimpleFunc.integrable_of_isFiniteMeasure s)
    rw [eLpNorm_one_eq_lintegral_eNorm] at hs_lt
    have heq : ENNReal.ofReal (∫ t, |f' t - s t| ∂ν) = ∫⁻ t, ‖f' t - s t‖ₑ ∂ν := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hsub_int]
      simp [Real.norm_eq_abs]
    have hs_lt' : ENNReal.ofReal (∫ t, |f' t - s t| ∂ν) < ENNReal.ofReal (ε / 2) := by
      simpa [heq] using hs_lt
    have hlt1 : ∫ t, |f' t - s t| ∂ν < ε / 2 := (ENNReal.ofReal_lt_ofReal_iff hε2).mp hs_lt'
    simpa [abs_sub_comm] using hlt1
    exact hsub_int.aestronglyMeasurable
  let M : ℝ := ∑ v ∈ s.range, |v|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun v _ => abs_nonneg v
  let δ : ℝ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by positivity
  have hF_ex : ∀ v ∈ s.range, ∃ F : Finset (ℝ × ℝ),
      ν (symmDiff (s ⁻¹' {v}) (⋃ p ∈ F, Set.Ico p.1 p.2)) < ENNReal.ofReal δ :=
    fun v _ => exists_finset_Ico_approx ν (s.measurableSet_fiber v) hδ
  choose F hF using hF_ex
  let V : ℝ → Set ℝ := fun v =>
    if hv : v ∈ s.range then ⋃ p ∈ F v hv, Set.Ico p.1 p.2 else ∅
  let pts : Finset ℝ := s.range.attach.biUnion fun v =>
    (F v.1 v.2).biUnion fun p => {p.1, p.2}
  let k : ℕ := pts.card - 1
  let g_real : ℝ → ℝ := fun t => ∑ v ∈ s.range, (V v).indicator (fun _ => v) t
  have hstep_ex : ∃ g ∈ HCls k M, ∀ x : Fin 1 → ℝ, g x = g_real (x 0) := by
    by_cases hpts : pts.card = 0
    · have hk0 : k = 0 := by simp [k, hpts]
      rw [hk0]
      refine ⟨stepFun 0 (fun _ => 0) Fin.elim0, ?_, ?_⟩
      · refine ⟨fun _ => 0, Fin.elim0, fun _ _ _ => le_rfl, fun j => Fin.elim0 j, rfl⟩
      · intro x
        have hV_empty : ∀ v ∈ s.range, V v = ∅ := by
          intro v hv
          by_contra hne
          have hmem_ne : (F v hv).Nonempty := by
            by_contra he
            rw [Finset.not_nonempty_iff_eq_empty] at he
            exact hne (by simp [V, he])
          obtain ⟨p, hp⟩ := hmem_ne
          have hmem_p : p.1 ∈ pts := by
            refine Finset.mem_biUnion.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, ?_⟩
            refine Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩
          simp [Finset.card_eq_zero.mp hpts] at hmem_p
        have h0 : g_real (x 0) = 0 :=
          Finset.sum_eq_zero fun v hv => by simp [hV_empty v hv]
        simp [stepFun, h0]
    · have hk1 : k + 1 = pts.card := Nat.sub_add_cancel (Nat.pos_of_ne_zero hpts)
      let ePts : Fin (k + 1) ↪o ℝ := pts.orderEmbOfFin hk1.symm
      let a : Fin (k + 1) → ℝ := fun i => ePts i
      let c : Fin k → ℝ := fun j =>
        ∑ v ∈ s.range, if Set.Ico (a j.castSucc) (a j.succ) ⊆ V v then v else 0
      refine ⟨stepFun k a c, ⟨a, c, ePts.monotone, ?_, rfl⟩, ?_⟩
      · intro j
        calc |c j| ≤ ∑ v ∈ s.range, |if Set.Ico (a j.castSucc) (a j.succ) ⊆ V v then v else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ v ∈ s.range, |v| := Finset.sum_le_sum fun v _ => by split_ifs <;> simp
      · intro x
        let t := x 0
        have hmem_pts : ∀ v (hv : v ∈ s.range) p (hp : p ∈ F v hv),
            p.1 ∈ Set.range a ∧ p.2 ∈ Set.range a := by
          intro v hv p hp
          have h1 : p.1 ∈ pts := Finset.mem_biUnion.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _,
            Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩⟩
          have h2 : p.2 ∈ pts := Finset.mem_biUnion.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _,
            Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩⟩
          have hrange : Set.range a = (pts : Set ℝ) :=
            Finset.range_orderEmbOfFin pts hk1.symm
          rw [hrange]
          exact ⟨h1, h2⟩
        by_cases hbin : ∃ j : Fin k, t ∈ Set.Ico (a j.castSucc) (a j.succ)
        · obtain ⟨j₀, hj₀⟩ := hbin
          have hlhs : stepFun k a c x = c j₀ := by
            unfold stepFun
            rw [Finset.sum_eq_single j₀]
            · simp [t, hj₀]
            · intro j _ hne
              refine Set.indicator_of_notMem (fun hj => hne ?_) _
              by_contra hne'
              rcases lt_or_gt_of_ne hne' with hlt | hgt
              · have := ePts.monotone (show j.succ ≤ j₀.castSucc from Nat.succ_le_of_lt hlt)
                linarith [hj.2, hj₀.1]
              · have := ePts.monotone (show j₀.succ ≤ j.castSucc from Nat.succ_le_of_lt hgt)
                linarith [hj₀.2, hj.1]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          rw [hlhs]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hiff : t ∈ V v ↔ Set.Ico (a j₀.castSucc) (a j₀.succ) ⊆ V v := by
            constructor
            · intro htV
              simp only [V, dite_eq_left hv, mem_iUnion] at htV
              obtain ⟨p, hp, htp⟩ := htV
              obtain ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := hmem_pts v hv p hp
              have hi₁_le : i₁ ≤ j₀.castSucc := by
                by_contra hgt
                have hge : j₀.succ ≤ i₁ := Nat.succ_le_of_lt (lt_of_not_ge hgt)
                have : a j₀.succ ≤ p.1 := hi₁ ▸ ePts.monotone hge
                linarith [hj₀.2, htp.1]
              have hi₂_ge : j₀.succ ≤ i₂ := by
                by_contra hlt
                have hle : i₂ ≤ j₀.castSucc := Nat.le_of_lt_succ (lt_of_not_ge hlt)
                have : p.2 ≤ a j₀.castSucc := hi₂ ▸ ePts.monotone hle
                linarith [hj₀.1, htp.2]
              intro u hu
              simp only [V, dite_eq_left hv, mem_iUnion]
              refine ⟨p, hp, ?_, ?_⟩
              · exact (show p.1 ≤ a j₀.castSucc by rw [← hi₁]; exact ePts.monotone hi₁_le).trans hu.1
              · exact lt_of_lt_of_le hu.2 (show a j₀.succ ≤ p.2 by rw [← hi₂]; exact ePts.monotone hi₂_ge)
            · intro hsub; exact hsub hj₀
          by_cases htV : t ∈ V v
          · rw [ite_eq_left (hiff.mp htV)]
            exact (Set.indicator_of_mem htV (fun _ => v)).symm
          · rw [ite_eq_right (mt hiff.mpr htV)]
            exact (Set.indicator_of_notMem htV (fun _ => v)).symm
        · push Not at hbin
          have hlhs : stepFun k a c x = 0 :=
            Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hbin j) _
          have hnoV : ∀ v ∈ s.range, t ∉ V v := by
            intro v hv htV
            simp only [V, dite_eq_left hv, mem_iUnion] at htV
            obtain ⟨p, hp, htp⟩ := htV
            obtain ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := hmem_pts v hv p hp
            have hlow : a ⟨0, Nat.succ_pos k⟩ ≤ t :=
              (ePts.monotone (Nat.zero_le _)).trans (hi₁ ▸ htp.1)
            have hhigh : t < a ⟨k, Nat.lt_succ_self k⟩ :=
              lt_of_lt_of_le htp.2 (hi₂ ▸ ePts.monotone (Nat.le_of_lt_succ i₂.2))
            let Slt : Finset (Fin (k + 1)) := Finset.univ.filter (fun i => a i ≤ t)
            have hSlt_ne : Slt.Nonempty := ⟨⟨0, Nat.succ_pos k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow⟩⟩
            let imax := Slt.max' hSlt_ne
            have himax_le : a imax ≤ t := (Finset.mem_filter.mp (Finset.max'_mem Slt hSlt_ne)).2
            have himax_lt : imax.1 < k := by
              by_contra hge
              have hlast : imax = ⟨k, Nat.lt_succ_self k⟩ :=
                Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ imax.2) (Nat.le_of_not_lt hge))
              linarith [hlast ▸ himax_le, hhigh]
            let j₀ : Fin k := ⟨imax.1, himax_lt⟩
            have hnext : t < a j₀.succ := by
              by_contra hle
              have hmem : j₀.succ ∈ Slt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hle⟩
              have := Finset.le_max' Slt j₀.succ hmem
              exact absurd this (by show ¬ imax.1 + 1 ≤ imax.1; omega)
            exact hbin j₀ ⟨himax_le, hnext⟩
          rw [hlhs]
          exact (Finset.sum_eq_zero fun v hv => Set.indicator_of_notMem (hnoV v hv) _).symm
  obtain ⟨g, hg_mem, hg_eq⟩ := hstep_ex
  have integrable_sum_aux : ∀ {S : Finset ℝ} {h : ℝ → ℝ → ℝ},
      (∀ v ∈ S, Integrable (h v) ν) → Integrable (fun t => ∑ v ∈ S, h v t) ν := by
    intro S h hS
    induction S using Finset.cons_induction with
    | empty => simp
    | cons v s' hv ih =>
      simp only [Finset.sum_cons]
      exact (hS v (Finset.mem_cons_self _ _)).add (ih fun w hw => hS w (Finset.mem_cons_of_mem hw))
  have integral_sum_aux : ∀ {S : Finset ℝ} {h : ℝ → ℝ → ℝ},
      (∀ v ∈ S, Integrable (h v) ν) →
      ∫ t, (∑ v ∈ S, h v t) ∂ν = ∑ v ∈ S, ∫ t, h v t ∂ν := by
    intro S h hS
    induction S using Finset.cons_induction with
    | empty => simp
    | cons v s' hv ih =>
      simp only [Finset.sum_cons]
      rw [integral_add (hS v (Finset.mem_cons_self _ _))
        (integrable_sum_aux fun w hw => hS w (Finset.mem_cons_of_mem hw)),
        ih fun w hw => hS w (Finset.mem_cons_of_mem hw)]
  have hVm_all : ∀ v ∈ s.range, MeasurableSet (V v) := by
    intro v hv
    simp only [V, dite_eq_left hv]
    exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico
  have hg_int : Integrable g_real ν :=
    integrable_sum_aux fun v hv => (integrable_const v).indicator (hVm_all v hv)
  have hdiff_le : ∫ t, |g_real t - s t| ∂ν < ε / 2 := by
    have hpt : ∀ t : ℝ, |g_real t - s t| ≤
        ∑ v ∈ s.range, |v| * (symmDiff (s ⁻¹' {v}) (V v)).indicator (fun _ => (1 : ℝ)) t := by
      intro t
      have hs_eq : s t = ∑ v ∈ s.range, (s ⁻¹' {v}).indicator (fun _ => v) t := by
        rw [Finset.sum_eq_single (s t)]
        · simp
        · intro v _ hne; exact Set.indicator_of_notMem (by simp [hne.symm]) _
        · intro h; exact absurd (SimpleFunc.mem_range_self s t) h
      rw [hs_eq, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ v ∈ s.range, |(V v).indicator (fun _ => v) t - (s ⁻¹' {v}).indicator (fun _ => v) t| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ v ∈ s.range, |v| * (symmDiff (s ⁻¹' {v}) (V v)).indicator (fun _ => (1 : ℝ)) t := by
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases h1 : t ∈ s ⁻¹' {v} <;> by_cases h2 : t ∈ V v <;>
              simp [Set.mem_symmDiff, h1, h2]
    have hsd_int : ∀ v ∈ s.range,
        Integrable (fun t => |v| * (symmDiff (s ⁻¹' {v}) (V v)).indicator (fun _ => (1 : ℝ)) t) ν :=
      fun v hv => ((integrable_const (1 : ℝ)).indicator ((s.measurableSet_fiber v).symmDiff (hVm_all v hv))).const_mul |v|
    have hmono := integral_mono (hg_int.sub (SimpleFunc.integrable_of_isFiniteMeasure s)).abs
      (integrable_sum_aux hsd_int) hpt
    rw [integral_sum_aux hsd_int] at hmono
    have hbound : ∑ v ∈ s.range,
        ∫ t, |v| * (symmDiff (s ⁻¹' {v}) (V v)).indicator (fun _ => (1 : ℝ)) t ∂ν ≤ M * δ := by
      calc _ = ∑ v ∈ s.range, |v| * (ν (symmDiff (s ⁻¹' {v}) (V v))).toReal := by
            refine Finset.sum_congr rfl fun v hv => ?_
            rw [integral_const_mul, integral_indicator_const (1 : ℝ) ((s.measurableSet_fiber v).symmDiff (hVm_all v hv))]
            simp [Measure.real]
        _ ≤ ∑ v ∈ s.range, |v| * δ := by
            refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (abs_nonneg v)
            have hlt : ν (symmDiff (s ⁻¹' {v}) (V v)) < ENNReal.ofReal δ := by
              simp only [V, dite_eq_left hv]
              exact hF v hv
            exact ENNReal.toReal_le_of_le_ofReal hδ.le hlt.le
        _ = M * δ := (Finset.sum_mul _ _ _).symm
    have hMδ : M * δ < ε / 2 := by
      dsimp only [δ]
      rw [← mul_div_assoc]
      have : M * ε < (ε / 2) * (2 * (M + 1)) := by nlinarith
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (M + 1))).mpr this
    exact lt_of_le_of_lt (hmono.trans hbound) hMδ
  refine ⟨k, M, hM_nn, g, hg_mem, ?_⟩
  have hchg : ∫ x, |g x - f x| ∂μ = ∫ t, |g_real t - f' t| ∂ν := by
    have hmeas_gf : AEStronglyMeasurable (fun t => |g_real t - f' t|) ν :=
      (hg_int.sub hf'_int).abs.aestronglyMeasurable
    rw [integral_map e1.measurable.aemeasurable hmeas_gf]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hx_eq : e1.symm (e1 x) = x := e1.symm_apply_apply x
    show |g x - f x| = |g_real (e1 x) - f (e1.symm (e1 x))|
    rw [hg_eq x, hx_eq]
    rfl
  have htri : ∫ t, |g_real t - f' t| ∂ν ≤ ∫ t, |g_real t - s t| ∂ν + ∫ t, |s t - f' t| ∂ν := by
    have hi1 : Integrable (fun t => |g_real t - s t|) ν :=
      (hg_int.sub (SimpleFunc.integrable_of_isFiniteMeasure s)).abs
    have hi2 : Integrable (fun t => |s t - f' t|) ν :=
      ((SimpleFunc.integrable_of_isFiniteMeasure s).sub hf'_int).abs
    rw [← integral_add hi1 hi2]
    exact integral_mono (hg_int.sub hf'_int).abs (hi1.add hi2) (fun t => abs_sub_le (g_real t) (s t) (f' t))
  calc ∫ x, |g x - f x| ∂μ = ∫ t, |g_real t - f' t| ∂ν := hchg
    _ ≤ ∫ t, |g_real t - s t| ∂ν + ∫ t, |s t - f' t| ∂ν := htri
    _ < ε / 2 + ε / 2 := add_lt_add hdiff_le hs_int_lt
    _ = ε := add_halves ε

lemma lMAPE_le_iff (c y τ : ℝ) :
    ENNReal.ofReal τ ≤ lMAPE c y ↔
      if y = 0 then (τ ≤ 1 ∨ c ≠ 0) else (c ≤ y - |y| * τ ∨ y + |y| * τ ≤ c) := by
  by_cases hy : y = 0
  · subst hy
    simp only [lMAPE, ite_true]
    by_cases hc : c = 0
    · simp [hc, ENNReal.ofReal_le_one]
    · simp [hc]
  · simp only [lMAPE, ite_eq_right hy]
    by_cases hτ : τ < 0
    · have h1 : ENNReal.ofReal τ = 0 := ENNReal.ofReal_of_nonpos hτ.le
      simp only [h1, zero_le, true_iff]
      have : 0 < |y| * (-τ) := mul_pos (abs_pos.mpr hy) (neg_pos.mpr hτ)
      by_cases hle : c ≤ y
      · left; linarith
      · right; linarith
    · push Not at hτ
      rw [ENNReal.ofReal_le_ofReal_iff (div_nonneg (abs_nonneg _) (abs_nonneg _)),
        le_div_iff₀ (abs_pos.mpr hy), mul_comm τ, le_abs]
      constructor
      · rintro (h | h)
        · right; linarith
        · left; linarith
      · rintro (h | h)
        · right; linarith
        · left; linarith

-- === MODULE: M02_Main.lean ===
noncomputable def ind12 (s : Set ℝ) (x : Fin 1 → ℝ) : ℝ :=
  1 + sᶜ.indicator (fun _ => (1 : ℝ)) (x 0)

lemma ind12_of_mem {s : Set ℝ} {x : Fin 1 → ℝ} (h : x 0 ∈ s) : ind12 s x = 1 := by
  simp [ind12, h]

lemma ind12_of_notMem {s : Set ℝ} {x : Fin 1 → ℝ} (h : x 0 ∉ s) : ind12 s x = 2 := by
  simp [ind12, h]
  norm_num

lemma ind12_eq_one_iff {s : Set ℝ} {x : Fin 1 → ℝ} : ind12 s x = 1 ↔ x 0 ∈ s := by
  by_cases h : x 0 ∈ s
  · simp [ind12_of_mem h, h]
  · simp [ind12_of_notMem h, h]

lemma ind12_eq_one_or_two (s : Set ℝ) (x : Fin 1 → ℝ) : ind12 s x = 1 ∨ ind12 s x = 2 := by
  by_cases h : x 0 ∈ s
  · exact Or.inl (ind12_of_mem h)
  · exact Or.inr (ind12_of_notMem h)

lemma measurable_ind12 {s : Set ℝ} (hs : MeasurableSet s) : Measurable (ind12 s) :=
  measurable_const.add ((measurable_const.indicator hs.compl).comp (measurable_pi_apply 0))

lemma pow_ineq_96 : ∀ x : ℕ, 1 ≤ x → 96 * x ^ 2 < 2 ^ (8 * x) := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ y hy ih =>
    calc 96 * (y + 1) ^ 2 ≤ 4 * (96 * y ^ 2) := by nlinarith
      _ < 4 * 2 ^ (8 * y) := by omega
      _ ≤ 256 * 2 ^ (8 * y) := by omega
      _ = 2 ^ (8 * (y + 1)) := by rw [Nat.mul_succ, pow_add]; ring

lemma vcDim_union_bound {I : Type} [LinearOrder I] (C : I → Set ℝ)
    (hC : Monotone C) (k : ℕ) (M : ℝ) :
    vcDim (H_plus_MAPE
      (({ind12 (C i) | i : I} ∪ {fun _ => (1 : ℝ)}) ∪ HCls k M)) ≤
      ((16 * (k + 1) ^ 2 : ℕ) : ENat) := by
  classical
  let G0 : Set ((Fin 1 → ℝ) → ℝ) := {ind12 (C i) | i : I} ∪ {fun _ => (1 : ℝ)}
  let G := G0 ∪ HCls k M
  unfold vcDim
  apply sSup_le
  rintro p ⟨S, rfl, hS⟩
  by_contra hgt
  push Not at hgt
  have hge : 16 * (k + 1) ^ 2 ≤ S.card := by
    have : 16 * (k + 1) ^ 2 < S.card := by exact_mod_cast hgt
    exact this.le
  let m : ℕ := 16 * (k + 1) ^ 2
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hge
  have hTcard_m : T.card = m := hTcard
  have hTshat : shatters (H_plus_MAPE G) T := by
    intro θ
    let θ' : S → Bool := fun z => if hz : z.1 ∈ T then θ ⟨z.1, hz⟩ else false
    obtain ⟨h, hhG, hhθ⟩ := hS θ'
    exact ⟨h, hhG, fun z => by simpa [θ', z.2] using hhθ ⟨z.1, hTS z.2⟩⟩
  let allP : Finset (T → Bool) := Finset.univ
  have hallP_card : allP.card = 2 ^ m := by
    simp [allP, hTcard_m]
  have hcov : ∀ θ ∈ allP, ∃ g ∈ G, ∀ z : T,
      decide (ENNReal.ofReal z.1.2.2 ≤ lMAPE (g z.1.1) z.1.2.1) = θ z := by
    intro θ _
    obtain ⟨h, ⟨g, hg, rfl⟩, hh⟩ := hTshat θ
    exact ⟨g, hg, hh⟩
  let P0 := allP.filter fun θ => ∃ g ∈ G0, ∀ z : T,
      decide (ENNReal.ofReal z.1.2.2 ≤ lMAPE (g z.1.1) z.1.2.1) = θ z
  let P1 := allP.filter fun θ => ∃ g ∈ HCls k M, ∀ z : T,
      decide (ENNReal.ofReal z.1.2.2 ≤ lMAPE (g z.1.1) z.1.2.1) = θ z
  have hsub_u : allP ⊆ P0 ∪ P1 := by
    intro θ hθ
    obtain ⟨g, hg, hgt'⟩ := hcov θ hθ
    rcases hg with hg0 | hg1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hθ, g, hg0, hgt'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hθ, g, hg1, hgt'⟩)
  have hP0_card : P0.card ≤ m + 1 := by
    let memSet : ((Fin 1 → ℝ) → ℝ) → Finset T := fun g =>
      T.attach.filter (fun z => g z.1.1 = 1)
    have hch : ∀ g₁ ∈ G0, ∀ g₂ ∈ G0, memSet g₁ ⊆ memSet g₂ ∨ memSet g₂ ⊆ memSet g₁ := by
      intro g₁ hg₁ g₂ hg₂
      rcases hg₁ with ⟨i₁, rfl⟩ | rfl <;> rcases hg₂ with ⟨i₂, rfl⟩ | rfl
      · rcases le_total i₁ i₂ with hle | hle
        · left
          intro z hz
          simp only [memSet, Finset.mem_filter, Finset.mem_attach, true_and, ind12_eq_one_iff] at hz ⊢
          exact hC hle hz
        · right
          intro z hz
          simp only [memSet, Finset.mem_filter, Finset.mem_attach, true_and, ind12_eq_one_iff] at hz ⊢
          exact hC hle hz
      · left; intro z _; simp [memSet]
      · right; intro z _; simp [memSet]
      · left; exact Finset.Subset.rfl
    let enc : (T → Bool) → Fin (m + 1) := fun θ =>
      if h : ∃ g ∈ G0, ∀ z : T, decide (ENNReal.ofReal z.1.2.2 ≤ lMAPE (g z.1.1) z.1.2.1) = θ z then
        ⟨(memSet (Classical.choose h)).card,
          Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp [hTcard_m]))⟩
      else ⟨0, Nat.succ_pos m⟩
    have hinj : Set.InjOn enc (P0 : Set (T → Bool)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      have h1 : ∃ g ∈ G0, ∀ z : T, decide (ENNReal.ofReal z.1.2.2 ≤ lMAPE (g z.1.1) z.1.2.1) = θ₁ z :=
        (Finset.mem_filter.mp hθ₁).2
      have h2 : ∃ g ∈ G0, ∀ z : T, decide (ENNReal.ofReal z.1.2.2 ≤ lMAPE (g z.1.1) z.1.2.1) = θ₂ z :=
        (Finset.mem_filter.mp hθ₂).2
      have hcard : (memSet (Classical.choose h1)).card = (memSet (Classical.choose h2)).card := by
        have h1' : enc θ₁ = ⟨(memSet (Classical.choose h1)).card,
            Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp [hTcard_m]))⟩ :=
          dite_eq_left h1
        have h2' : enc θ₂ = ⟨(memSet (Classical.choose h2)).card,
            Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp [hTcard_m]))⟩ :=
          dite_eq_left h2
        rw [h1', h2'] at heq
        exact congrArg Fin.val heq
      have hmeq : memSet (Classical.choose h1) = memSet (Classical.choose h2) := by
        rcases hch _ (Classical.choose_spec h1).1 _ (Classical.choose_spec h2).1 with hsub | hsub
        · exact Finset.eq_of_subset_of_card_le hsub hcard.ge
        · exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
      funext z
      rw [← (Classical.choose_spec h1).2 z, ← (Classical.choose_spec h2).2 z]
      have hz_iff : Classical.choose h1 z.1.1 = 1 ↔ Classical.choose h2 z.1.1 = 1 := by
        have hm := Finset.ext_iff.mp hmeq z
        simp only [memSet, Finset.mem_filter, Finset.mem_attach, true_and] at hm
        exact hm
      have hval1 : Classical.choose h1 z.1.1 = 1 ∨ Classical.choose h1 z.1.1 = 2 := by
        rcases (Classical.choose_spec h1).1 with ⟨i, hi⟩ | hi
        · rw [← hi]; exact ind12_eq_one_or_two _ _
        · rw [hi]; exact Or.inl rfl
      have hval2 : Classical.choose h2 z.1.1 = 1 ∨ Classical.choose h2 z.1.1 = 2 := by
        rcases (Classical.choose_spec h2).1 with ⟨i, hi⟩ | hi
        · rw [← hi]; exact ind12_eq_one_or_two _ _
        · rw [hi]; exact Or.inl rfl
      have hgz : Classical.choose h1 z.1.1 = Classical.choose h2 z.1.1 := by
        rcases hval1 with hv1 | hv1 <;> rcases hval2 with hv2 | hv2
        · linarith
        · have := hz_iff.mp hv1; linarith
        · have := hz_iff.mpr hv2; linarith
        · linarith
      rw [hgz]
    calc P0.card ≤ Fintype.card (Fin (m + 1)) := by
          simpa using Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) hinj
      _ = m + 1 := Fintype.card_fin _
  have hP1_card : P1.card ≤ (m + 1) ^ (k + 1) * (4 * m + 2) ^ k := by
    let thrOf : ((Fin 1 → ℝ) × ℝ × ℝ) → Finset ℝ := fun z =>
      if z.2.1 = 0 then {0} else {z.2.1 - |z.2.1| * z.2.2, z.2.1 + |z.2.1| * z.2.2}
    let Pthr : Finset ℝ := T.biUnion thrOf
    have hPthr_card : Pthr.card ≤ 2 * m := by
      calc Pthr.card ≤ ∑ z ∈ T, (thrOf z).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ T, 2 := Finset.sum_le_sum fun z _ => by
            dsimp only [thrOf]; split_ifs
            · norm_num
            · exact (Finset.card_insert_le _ _).trans (by norm_num)
        _ = 2 * m := by simp [hTcard_m, mul_comm]
    let Code := (Fin (k + 1) → Fin (m + 1)) × (Fin k → Fin (2 * m + 1) × Bool)
    have hCode_card : Fintype.card Code = (m + 1) ^ (k + 1) * (4 * m + 2) ^ k := by
      simp [Code, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_bool]
      ring
    let codeOf (a : Fin (k + 1) → ℝ) (c : Fin k → ℝ) : Code :=
      (fun i => ⟨(T.filter fun z => z.1 0 < a i).card,
          Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq hTcard_m)⟩,
       fun j => (⟨(Pthr.filter fun p => p < c j).card,
          Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hPthr_card)⟩,
          decide (c j ∈ Pthr)))
    let enc : (T → Bool) → Code := fun θ =>
      if h : ∃ g ∈ HCls k M, ∀ z : T, decide (ENNReal.ofReal z.1.2.2 ≤ lMAPE (g z.1.1) z.1.2.1) = θ z then
        let h2 := (Classical.choose_spec h).1
        codeOf (Classical.choose h2) (Classical.choose (Classical.choose_spec h2))
      else (fun _ => ⟨0, Nat.succ_pos m⟩, fun _ => (⟨0, Nat.succ_pos _⟩, false))
    have hinj : Set.InjOn enc (P1 : Set (T → Bool)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      have h1 : ∃ g ∈ HCls k M, ∀ z : T, decide (ENNReal.ofReal z.1.2.2 ≤ lMAPE (g z.1.1) z.1.2.1) = θ₁ z :=
        (Finset.mem_filter.mp hθ₁).2
      have h2 : ∃ g ∈ HCls k M, ∀ z : T, decide (ENNReal.ofReal z.1.2.2 ≤ lMAPE (g z.1.1) z.1.2.1) = θ₂ z :=
        (Finset.mem_filter.mp hθ₂).2
      let a₁ := Classical.choose (Classical.choose_spec h1).1
      let c₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec h1).1)
      have hspec1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h1).1)
      let a₂ := Classical.choose (Classical.choose_spec h2).1
      let c₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec h2).1)
      have hspec2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h2).1)
      have hcode : codeOf a₁ c₁ = codeOf a₂ c₂ := by
        simpa only [enc, dite_eq_left h1, dite_eq_left h2] using heq
      have hbin_iff : ∀ (i : Fin (k + 1)) (z : T), a₁ i ≤ z.1.1 0 ↔ a₂ i ≤ z.1.1 0 := by
        intro i z
        have hc_eq : (T.filter fun w => w.1 0 < a₁ i).card = (T.filter fun w => w.1 0 < a₂ i).card :=
          congrArg (fun u : Code => (u.1 i).1) hcode
        have hf_eq : (T.filter fun w => w.1 0 < a₁ i) = (T.filter fun w => w.1 0 < a₂ i) := by
          rcases le_total (a₁ i) (a₂ i) with hle | hle
          · exact Finset.eq_of_subset_of_card_le
              (fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
                lt_of_lt_of_le (Finset.mem_filter.mp hw).2 hle⟩) hc_eq.ge
          · exact (Finset.eq_of_subset_of_card_le
              (fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
                lt_of_lt_of_le (Finset.mem_filter.mp hw).2 hle⟩) hc_eq.le).symm
        have hlt_iff : z.1.1 0 < a₁ i ↔ z.1.1 0 < a₂ i := by
          have := Finset.ext_iff.mp hf_eq z.1
          simpa [z.2] using this
        have hnl := not_congr hlt_iff
        rwa [not_lt, not_lt] at hnl
      have hpat_iff : ∀ (j : Fin k) (p : ℝ), p ∈ Pthr →
          ((c₁ j < p ↔ c₂ j < p) ∧ (c₁ j = p ↔ c₂ j = p) ∧ (p < c₁ j ↔ p < c₂ j)) := by
        intro j p hp
        have hc_eq : (Pthr.filter fun q => q < c₁ j).card = (Pthr.filter fun q => q < c₂ j).card :=
          congrArg (fun u : Code => (u.2 j).1.1) hcode
        have hf_eq : (Pthr.filter fun q => q < c₁ j) = (Pthr.filter fun q => q < c₂ j) := by
          rcases le_total (c₁ j) (c₂ j) with hle | hle
          · exact Finset.eq_of_subset_of_card_le
              (fun q hq => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
                lt_of_lt_of_le (Finset.mem_filter.mp hq).2 hle⟩) hc_eq.ge
          · exact (Finset.eq_of_subset_of_card_le
              (fun q hq => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
                lt_of_lt_of_le (Finset.mem_filter.mp hq).2 hle⟩) hc_eq.le).symm
        have hlt1 : p < c₁ j ↔ p < c₂ j := by
          have := Finset.ext_iff.mp hf_eq p
          simpa [hp] using this
        have hm_iff : c₁ j ∈ Pthr ↔ c₂ j ∈ Pthr := by
          have hdec := congrArg (fun u : Code => (u.2 j).2) hcode
          dsimp only [codeOf] at hdec
          exact decide_eq_decide.mp hdec
        have heq_p : c₁ j = p ↔ c₂ j = p := by
          constructor
          · intro hcp
            have hc2m : c₂ j ∈ Pthr := hm_iff.mp (hcp.symm ▸ hp)
            have hnot1 : ¬ c₂ j < c₁ j := by
              intro h
              have hmem : c₂ j ∈ Pthr.filter (fun q => q < c₁ j) :=
                Finset.mem_filter.mpr ⟨hc2m, h⟩
              rw [hf_eq] at hmem
              exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
            have hnot2 : ¬ c₁ j < c₂ j := by
              intro h
              have hmem : c₁ j ∈ Pthr.filter (fun q => q < c₂ j) :=
                Finset.mem_filter.mpr ⟨hcp.symm ▸ hp, h⟩
              rw [← hf_eq] at hmem
              exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
            linarith
          · intro hcp
            have hc1m : c₁ j ∈ Pthr := hm_iff.mpr (hcp.symm ▸ hp)
            have hnot1 : ¬ c₁ j < c₂ j := by
              intro h
              have hmem : c₁ j ∈ Pthr.filter (fun q => q < c₂ j) :=
                Finset.mem_filter.mpr ⟨hc1m, h⟩
              rw [← hf_eq] at hmem
              exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
            have hnot2 : ¬ c₂ j < c₁ j := by
              intro h
              have hmem : c₂ j ∈ Pthr.filter (fun q => q < c₁ j) :=
                Finset.mem_filter.mpr ⟨hcp.symm ▸ hp, h⟩
              rw [hf_eq] at hmem
              exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
            linarith
        have hgt1 : c₁ j < p ↔ c₂ j < p := by
          have h1 : ¬ (p < c₁ j ∨ c₁ j = p) ↔ ¬ (p < c₂ j ∨ c₂ j = p) :=
            not_congr (or_congr hlt1 heq_p)
          constructor <;> intro h
          · rcases lt_trichotomy (c₂ j) p with h' | h' | h'
            · exact h'
            · exact absurd (Or.inr h') (h1.mp (by push Not; exact ⟨h.le, h.ne⟩))
            · exact absurd (Or.inl h') (h1.mp (by push Not; exact ⟨h.le, h.ne⟩))
          · rcases lt_trichotomy (c₁ j) p with h' | h' | h'
            · exact h'
            · exact absurd (Or.inr h') (h1.mpr (by push Not; exact ⟨h.le, h.ne⟩))
            · exact absurd (Or.inl h') (h1.mpr (by push Not; exact ⟨h.le, h.ne⟩))
        exact ⟨hgt1, heq_p, hlt1⟩
      funext z
      rw [← (Classical.choose_spec h1).2 z, ← (Classical.choose_spec h2).2 z, hspec1.2.2, hspec2.2.2]
      have hmem_iff : ∀ j : Fin k,
          z.1.1 0 ∈ Set.Ico (a₁ j.castSucc) (a₁ j.succ) ↔
          z.1.1 0 ∈ Set.Ico (a₂ j.castSucc) (a₂ j.succ) := by
        intro j
        simp only [Set.mem_Ico]
        refine and_congr (hbin_iff j.castSucc z) ?_
        have hnl := not_congr (hbin_iff j.succ z)
        rwa [not_le, not_le] at hnl
      congr 1
      by_cases hbin : ∃ j : Fin k, z.1.1 0 ∈ Set.Ico (a₁ j.castSucc) (a₁ j.succ)
      · obtain ⟨j₀, hj₀⟩ := hbin
        have hj₀' : z.1.1 0 ∈ Set.Ico (a₂ j₀.castSucc) (a₂ j₀.succ) := (hmem_iff j₀).mp hj₀
        have heq1 : stepFun k a₁ c₁ z.1.1 = c₁ j₀ := by
          unfold stepFun
          rw [Finset.sum_eq_single j₀]
          · simp [hj₀]
          · intro j _ hne
            refine Set.indicator_of_notMem (fun hj => hne ?_) _
            by_contra hne'
            rcases lt_or_gt_of_ne hne' with hlt | hgt
            · have := hspec1.1 (show j.succ ≤ j₀.castSucc from Nat.succ_le_of_lt hlt)
              linarith [hj.2, hj₀.1]
            · have := hspec1.1 (show j₀.succ ≤ j.castSucc from Nat.succ_le_of_lt hgt)
              linarith [hj₀.2, hj.1]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        have heq2 : stepFun k a₂ c₂ z.1.1 = c₂ j₀ := by
          unfold stepFun
          rw [Finset.sum_eq_single j₀]
          · simp [hj₀']
          · intro j _ hne
            refine Set.indicator_of_notMem (fun hj => hne ?_) _
            by_contra hne'
            rcases lt_or_gt_of_ne hne' with hlt | hgt
            · have := hspec2.1 (show j.succ ≤ j₀.castSucc from Nat.succ_le_of_lt hlt)
              linarith [hj.2, hj₀'.1]
            · have := hspec2.1 (show j₀.succ ≤ j.castSucc from Nat.succ_le_of_lt hgt)
              linarith [hj₀'.2, hj.1]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        rw [heq1, heq2, lMAPE_le_iff, lMAPE_le_iff]
        by_cases hy : z.1.2.1 = 0
        · simp only [ite_eq_left hy]
          have h0m : (0 : ℝ) ∈ Pthr := Finset.mem_biUnion.mpr ⟨z.1, z.2, by simp [thrOf, hy]⟩
          exact propext (or_congr_right (not_congr (hpat_iff j₀ 0 h0m).2.1))
        · simp only [ite_eq_right hy]
          have hpm1 : z.1.2.1 - |z.1.2.1| * z.1.2.2 ∈ Pthr :=
            Finset.mem_biUnion.mpr ⟨z.1, z.2, by simp [thrOf, hy]⟩
          have hpm2 : z.1.2.1 + |z.1.2.1| * z.1.2.2 ∈ Pthr :=
            Finset.mem_biUnion.mpr ⟨z.1, z.2, by simp [thrOf, hy]⟩
          have hp1 := hpat_iff j₀ _ hpm1
          have hp2 := hpat_iff j₀ _ hpm2
          refine propext (or_congr ?_ ?_)
          · rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
            exact or_congr hp1.1 hp1.2.1
          · rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, eq_comm (a := z.1.2.1 + |z.1.2.1| * z.1.2.2)]
            exact or_congr hp2.2.2 hp2.2.1
      · push Not at hbin
        have hbin' : ∀ j : Fin k, z.1.1 0 ∉ Set.Ico (a₂ j.castSucc) (a₂ j.succ) :=
          fun j hj => hbin j ((hmem_iff j).mpr hj)
        have h10 : stepFun k a₁ c₁ z.1.1 = 0 :=
          Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hbin j) _
        have h20 : stepFun k a₂ c₂ z.1.1 = 0 :=
          Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hbin' j) _
        rw [h10, h20]
    calc P1.card ≤ Fintype.card Code := by
          simpa using Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) hinj
      _ = (m + 1) ^ (k + 1) * (4 * m + 2) ^ k := hCode_card
  have htotal : 2 ^ m ≤ (m + 1) + (m + 1) ^ (k + 1) * (4 * m + 2) ^ k := by
    calc 2 ^ m = allP.card := hallP_card.symm
      _ ≤ (P0 ∪ P1).card := Finset.card_le_card hsub_u
      _ ≤ P0.card + P1.card := Finset.card_union_le _ _
      _ ≤ (m + 1) + (m + 1) ^ (k + 1) * (4 * m + 2) ^ k := add_le_add hP0_card hP1_card
  have hbound : (m + 1) + (m + 1) ^ (k + 1) * (4 * m + 2) ^ k < 2 ^ m := by
    let x : ℕ := k + 1
    have hx : 1 ≤ x := Nat.succ_pos k
    have hm_eq : m = 16 * x ^ 2 := rfl
    have hm1 : 1 ≤ m := by nlinarith
    have h2 : 4 * m + 2 ≤ 6 * m := by omega
    have h3 : (m + 1) + (m + 1) ^ x * (4 * m + 2) ^ k ≤ (6 * m) ^ (2 * x) := by
      have ha : (m + 1) ^ x * (4 * m + 2) ^ k ≤ (6 * m) ^ x * (6 * m) ^ k :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) x) (Nat.pow_le_pow_left h2 k)
      have hb : (6 * m) ^ x * (6 * m) ^ k = (6 * m) ^ (x + k) := (pow_add _ _ _).symm
      have hc : 2 * (6 * m) ^ (x + k) ≤ (6 * m) ^ (2 * x) := by
        have h2x : 2 * x = (x + k) + 1 := by omega
        rw [h2x, pow_succ]
        nlinarith [show 2 ≤ 6 * m by omega]
      have hd : m + 1 ≤ (6 * m) ^ (x + k) := by
        calc m + 1 ≤ 6 * m := by omega
          _ = (6 * m) ^ 1 := (pow_one _).symm
          _ ≤ (6 * m) ^ (x + k) := Nat.pow_le_pow_right (by omega) (by omega)
      linarith
    have h4 : 96 * x ^ 2 < 2 ^ (8 * x) := pow_ineq_96 x hx
    have h5 : (6 * m) ^ (2 * x) < 2 ^ m := by
      have h6m : 6 * m = 96 * x ^ 2 := by rw [hm_eq]; ring
      rw [h6m]
      calc (96 * x ^ 2) ^ (2 * x) < (2 ^ (8 * x)) ^ (2 * x) :=
            Nat.pow_lt_pow_left h4 (by omega)
        _ = 2 ^ (8 * x * (2 * x)) := (pow_mul _ _ _).symm
        _ = 2 ^ m := by congr 1; rw [hm_eq]; ring
    exact lt_of_le_of_lt h3 h5
  exact not_lt_of_ge htotal hbound

theorem solution : ¬ Audit.A3847.claim_6 := by
  intro hclaim
  obtain ⟨μ, hμ_prob, I, hI_lin, C, hC_meas, hC_mono, hμ_C, hμ_Y, ⟨i₀, _⟩⟩ := exists_null_tower
  let := hI_lin
  let := hμ_prob
  let Y : Set ℝ := ⋃ i : I, C i
  let P0 : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => μ)
  let : IsProbabilityMeasure P0 := inferInstance
  let msΩ : MeasurableSpace (ULift (ℕ → ℝ)) := MeasurableSpace.comap ULift.down inferInstance
  let P : Measure (ULift (ℕ → ℝ)) := P0.map ULift.up
  have hup_meas : Measurable (ULift.up : (ℕ → ℝ) → ULift (ℕ → ℝ)) := by
    refine measurable_iff_comap_le.mpr ?_
    change MeasurableSpace.comap ULift.up (MeasurableSpace.comap ULift.down (inferInstance : MeasurableSpace (ℕ → ℝ))) ≤
      (inferInstance : MeasurableSpace (ℕ → ℝ))
    rw [MeasurableSpace.comap_comp]
    have hid : (ULift.down ∘ ULift.up : (ℕ → ℝ) → (ℕ → ℝ)) = id := rfl
    rw [hid, MeasurableSpace.comap_id]
  have hdown_meas : Measurable (ULift.down : ULift (ℕ → ℝ) → (ℕ → ℝ)) :=
    comap_measurable ULift.down
  have hP0_eq : P.map ULift.down = P0 := by
    rw [Measure.map_map hdown_meas hup_meas]
    exact Measure.map_id
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [Measure.map_apply hup_meas MeasurableSet.univ]
    simp⟩
  let := hP_prob
  let Z : ℕ → ULift (ℕ → ℝ) → (Fin 1 → ℝ) × ℝ :=
    fun i ω => (fun _ => ω.down i, (1 : ℝ))
  have hZ_meas : ∀ i, Measurable (Z i) := by
    intro i
    exact (measurable_pi_iff.mpr fun _ => (measurable_pi_apply i).comp hdown_meas).prodMk measurable_const
  let f1 : ℝ → (Fin 1 → ℝ) × ℝ := fun t => (fun _ => t, (1 : ℝ))
  have hf1_meas : Measurable f1 :=
    (measurable_pi_iff.mpr fun _ => measurable_id).prodMk measurable_const
  have hev_map : ∀ i, P.map (fun ω : ULift (ℕ → ℝ) => ω.down i) = μ := by
    intro i
    have hcomp : (fun ω : ULift (ℕ → ℝ) => ω.down i) = (fun s : ℕ → ℝ => s i) ∘ ULift.down := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) hdown_meas, hP0_eq]
    exact Measure.infinitePi_map_eval (fun _ : ℕ => μ) i
  have hZ_map : ∀ i, P.map (Z i) = μ.map f1 := by
    intro i
    have h1 : P.map (f1 ∘ fun ω : ULift (ℕ → ℝ) => ω.down i) =
        (P.map (fun ω : ULift (ℕ → ℝ) => ω.down i)).map f1 :=
      (Measure.map_map hf1_meas ((measurable_pi_apply i).comp hdown_meas)).symm
    change P.map (f1 ∘ fun ω : ULift (ℕ → ℝ) => ω.down i) = μ.map f1
    rw [h1, hev_map i]
  have hZ_indep : ProbabilityTheory.iIndepFun Z P := by
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map hZ_meas]
    simp_rw [hZ_map]
    have h1 : P.map ((fun s : ℕ → ℝ => fun i => f1 (s i)) ∘ ULift.down) =
        (P.map ULift.down).map (fun s : ℕ → ℝ => fun i => f1 (s i)) :=
      (Measure.map_map (measurable_pi_iff.mpr fun i => hf1_meas.comp (measurable_pi_apply i)) hdown_meas).symm
    change P.map ((fun s : ℕ → ℝ => fun i => f1 (s i)) ∘ ULift.down) = _
    rw [h1, hP0_eq]
    exact (Measure.infinitePi_map_pi (fun _ : ℕ => μ) (fun _ => hf1_meas))
  have hZ_ident : ∀ i, ProbabilityTheory.IdentDistrib (Z i) (Z 0) P P := fun i =>
    ⟨(hZ_meas i).aemeasurable, (hZ_meas 0).aemeasurable, (hZ_map i).trans (hZ_map 0).symm⟩
  have hZ_YL : ∀ᵐ ω ∂P, (1 : ℝ) ≤ |(Z 0 ω).2| := .of_forall fun _ => by simp [Z]
  let G0 : Set ((Fin 1 → ℝ) → ℝ) := {ind12 (C i) | i : I} ∪ {fun _ => (1 : ℝ)}
  let k_seq : ℕ → ℕ := fun n => Nat.log 2 (n + 1)
  let M_seq : ℕ → ℝ := fun n => (2 + Nat.log 2 (n + 1) : ℝ)
  let G : ℕ → Set ((Fin 1 → ℝ) → ℝ) := fun n => G0 ∪ HCls (k_seq n) (M_seq n)
  have hG_meas : ∀ n g, g ∈ G n → Measurable g := by
    intro n g hg
    rcases hg with (⟨i, rfl⟩ | rfl) | ⟨a, c, _, _, rfl⟩
    · exact measurable_ind12 (hC_meas i)
    · exact measurable_const
    · exact measurable_stepFun _ a c
  have hG_mono : ∀ n, G n ⊆ G (n + 1) := by
    intro n g hg
    rcases hg with hg0 | hg1
    · exact Or.inl hg0
    · refine Or.inr (HCls_mono' ?_ (by positivity) ?_ hg1)
      · exact Nat.log_mono_right (Nat.le_succ _)
      · have := Nat.log_mono_right (b := 2) (Nat.le_succ (n + 1))
        dsimp only [M_seq]
        exact_mod_cast Nat.add_le_add_left this 2
  have hG_approx : ∀ (ν : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure ν]
      (f : (Fin 1 → ℝ) → ℝ), Integrable f ν →
      ∀ ε : ℝ, 0 < ε → ∃ n, ∃ g ∈ G n, ∫ x, |g x - f x| ∂ν < ε := by
    intro ν _ f hf ε hε
    obtain ⟨k, M, hM_nn, g, hg, hlt⟩ := exists_stepFun_approx ν f hf ε hε
    let m0 : ℕ := max k ⌈M⌉₊
    let n : ℕ := 2 ^ m0 - 1
    have hlog : k_seq n = m0 := by
      have hn1 : n + 1 = 2 ^ m0 := Nat.sub_add_cancel (Nat.one_le_pow m0 2 (by norm_num))
      simp [k_seq, hn1, Nat.log_pow (by norm_num : 1 < 2)]
    refine ⟨n, g, Or.inr (HCls_mono' ?_ hM_nn ?_ hg), hlt⟩
    · rw [hlog]; exact le_max_left _ _
    · dsimp only [M_seq]
      have : (m0 : ℝ) ≥ M := (Nat.le_ceil M).trans (by exact_mod_cast le_max_right k ⌈M⌉₊)
      have hlog' : (Nat.log 2 (n + 1) : ℝ) = (m0 : ℝ) := by exact_mod_cast hlog
      linarith
  have hG_vc_le : ∀ n, vcDim (H_plus_MAPE (G n)) ≤ ((16 * (k_seq n + 1) ^ 2 : ℕ) : ENat) :=
    fun n => vcDim_union_bound C hC_mono (k_seq n) (M_seq n)
  have hG_vc_fin : ∀ n, vcDim (H_plus_MAPE (G n)) < ⊤ := fun n =>
    lt_of_le_of_lt (hG_vc_le n) (WithTop.coe_lt_top _)
  have hG_bdd : ∀ n, ∀ g ∈ G n, ∀ x, |g x| ≤ M_seq n := by
    intro n g hg x
    have h2M : (2 : ℝ) ≤ M_seq n := by dsimp only [M_seq]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 1))]
    rcases hg with (⟨i, rfl⟩ | rfl) | ⟨a, c, ha, hc, rfl⟩
    · rcases ind12_eq_one_or_two (C i) x with h1 | h2 <;> [rw [h1]; rw [h2]] <;> norm_num <;> linarith
    · norm_num; linarith
    · exact abs_stepFun_le _ a c _ ha hc (by linarith) x
  have hG_exists_bdd : ∀ n, ∃ M : ℝ, ∀ g ∈ G n, ∀ x, |g x| ≤ M :=
    fun n => ⟨M_seq n, hG_bdd n⟩
  have hMB_ge : ∀ n, (2 : ℝ) ≤ modelBound (G n) := by
    intro n
    have hCi_ne : (C i₀)ᶜ.Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at he
      have := hμ_C i₀
      rw [he, measure_univ] at this
      exact one_ne_zero this
    obtain ⟨t, ht⟩ := hCi_ne
    have hg0 : ind12 (C i₀) ∈ G n := Or.inl (Or.inl ⟨i₀, rfl⟩)
    have hbdd : BddAbove {r : ℝ | ∃ g ∈ G n, ∃ x, r = |g x|} :=
      ⟨M_seq n, by rintro _ ⟨g, hg, x, rfl⟩; exact hG_bdd n g hg x⟩
    refine le_csSup hbdd ⟨ind12 (C i₀), hg0, fun _ => t, ?_⟩
    rw [ind12_of_notMem ht]
    norm_num
  have hMB_le : ∀ n, modelBound (G n) ≤ M_seq n := by
    intro n
    refine csSup_le ⟨|(fun _ : Fin 1 → ℝ => (1 : ℝ)) (fun _ => 0)|, _, Or.inl (Or.inr rfl), fun _ => 0, rfl⟩ ?_
    rintro _ ⟨g, hg, x, rfl⟩
    exact hG_bdd n g hg x
  have hk_tend : Tendsto k_seq atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun K => ⟨2 ^ K, fun n hn => ?_⟩
    have : 2 ^ K ≤ n + 1 := by omega
    calc K = Nat.log 2 (2 ^ K) := (Nat.log_pow (by norm_num : 1 < 2) K).symm
      _ ≤ Nat.log 2 (n + 1) := Nat.log_mono_right this
  have hlim1 : Tendsto (fun n => ((vcDim (H_plus_MAPE (G n))).toNat : ℝ) *
      modelBound (G n) ^ 2 * Real.log (modelBound (G n)) / (n + 1 : ℕ)) atTop (nhds 0) := by
    have hzero : Tendsto (fun k : ℕ => 16 * ((k : ℝ) + 2) ^ 5 / (2 : ℝ) ^ k) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => (k : ℝ) ^ 5 / (2 : ℝ) ^ k) atTop (nhds 0) :=
        tendsto_pow_const_div_const_pow_of_one_lt 5 (by norm_num)
      have h2 := (h1.comp (tendsto_add_atTop_nat 2)).const_mul (64 : ℝ)
      simp only [mul_zero] at h2
      refine squeeze_zero (fun k => by positivity) (fun k => ?_) h2
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, pow_add]
      ring_nf
      exact le_rfl
    refine squeeze_zero (fun n => ?_) (fun n => ?_) (hzero.comp hk_tend)
    · have hmb2 : (1 : ℝ) ≤ modelBound (G n) := by linarith [hMB_ge n]
      have hlog_nn : 0 ≤ Real.log (modelBound (G n)) := Real.log_nonneg hmb2
      positivity
    · have hvc_nat : (vcDim (H_plus_MAPE (G n))).toNat ≤ 16 * (k_seq n + 1) ^ 2 := by
        have hle := hG_vc_le n
        cases hvc : vcDim (H_plus_MAPE (G n)) with
        | top =>
          rw [hvc] at hle
          exact absurd hle (not_le_of_gt (WithTop.coe_lt_top _))
        | coe v =>
          rw [hvc] at hle
          exact_mod_cast hle
      have hvc_r : ((vcDim (H_plus_MAPE (G n))).toNat : ℝ) ≤ 16 * ((k_seq n : ℝ) + 2) ^ 2 := by
        have : ((vcDim (H_plus_MAPE (G n))).toNat : ℝ) ≤ ((16 * (k_seq n + 1) ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hvc_nat
        push_cast at this
        nlinarith [Nat.cast_nonneg (α := ℝ) (k_seq n)]
      have hmb_nn : 0 ≤ modelBound (G n) := by linarith [hMB_ge n]
      have hmb_le' : modelBound (G n) ≤ (k_seq n : ℝ) + 2 := by
        dsimp only [M_seq] at hMB_le
        linarith [hMB_le n]
      have hlog_le : Real.log (modelBound (G n)) ≤ (k_seq n : ℝ) + 2 := by
        have := Real.log_le_sub_one_of_pos (by linarith [hMB_ge n] : 0 < modelBound (G n))
        linarith
      have hpow_le : (2 : ℝ) ^ (k_seq n) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
      have hnum : ((vcDim (H_plus_MAPE (G n))).toNat : ℝ) *
          modelBound (G n) ^ 2 * Real.log (modelBound (G n)) ≤ 16 * ((k_seq n : ℝ) + 2) ^ 5 := by
        have h1 : modelBound (G n) ^ 2 ≤ ((k_seq n : ℝ) + 2) ^ 2 :=
          pow_le_pow_left₀ hmb_nn hmb_le' 2
        have hlog_nn : 0 ≤ Real.log (modelBound (G n)) := Real.log_nonneg (by linarith [hMB_ge n])
        calc _ ≤ (16 * ((k_seq n : ℝ) + 2) ^ 2) * (((k_seq n : ℝ) + 2) ^ 2) * ((k_seq n : ℝ) + 2) := by
              gcongr
          _ = 16 * ((k_seq n : ℝ) + 2) ^ 5 := by ring
      calc ((vcDim (H_plus_MAPE (G n))).toNat : ℝ) *
            modelBound (G n) ^ 2 * Real.log (modelBound (G n)) / ((n + 1 : ℕ) : ℝ)
        _ ≤ (16 * ((k_seq n : ℝ) + 2) ^ 5) / ((n + 1 : ℕ) : ℝ) := by gcongr
        _ ≤ (16 * ((k_seq n : ℝ) + 2) ^ 5) / (2 : ℝ) ^ (k_seq n) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
  have hlim2 : ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun n =>
      ((n + 1 : ℕ) : ℝ) ^ (1 - δ) / modelBound (G n) ^ 2) atTop atTop := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    have hs2 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hinv0 : Tendsto (fun k : ℕ => ((k : ℝ) + 2) ^ 2 / (Real.sqrt 2) ^ k) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 / (Real.sqrt 2) ^ k) atTop (nhds 0) :=
        tendsto_pow_const_div_const_pow_of_one_lt 2 hs2
      have h2 := (h1.comp (tendsto_add_atTop_nat 2)).const_mul 2
      simp only [mul_zero] at h2
      refine squeeze_zero (fun k => by positivity) (fun k => ?_) h2
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, pow_add,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf
      exact le_rfl
    have htop : Tendsto (fun k : ℕ => (Real.sqrt 2) ^ k / ((k : ℝ) + 2) ^ 2) atTop atTop := by
      have hinv := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv0
        (.of_forall fun k => show (0 : ℝ) < ((k : ℝ) + 2) ^ 2 / (Real.sqrt 2) ^ k by positivity)).inv_tendsto_nhdsGT_zero
      refine hinv.congr fun k => ?_
      simp
    refine tendsto_atTop_mono (fun n => ?_) (htop.comp hk_tend)
    have hmb_le' : modelBound (G n) ^ 2 ≤ ((k_seq n : ℝ) + 2) ^ 2 := by
      refine pow_le_pow_left₀ (by linarith [hMB_ge n]) ?_ 2
      dsimp only [M_seq] at hMB_le
      linarith [hMB_le n]
    have hpow_le : (2 : ℝ) ^ (k_seq n) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
    have hsqrt_le : (Real.sqrt 2) ^ (k_seq n) ≤ ((n + 1 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h12, ← Real.sqrt_eq_rpow]
      have hsp : (Real.sqrt 2) ^ (k_seq n) = Real.sqrt ((2 : ℝ) ^ (k_seq n)) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      rw [hsp]
      exact Real.sqrt_le_sqrt hpow_le
    calc (Real.sqrt 2) ^ (k_seq n) / ((k_seq n : ℝ) + 2) ^ 2
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) / ((k_seq n : ℝ) + 2) ^ 2 := by gcongr
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) / modelBound (G n) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by nlinarith [hMB_ge n]) hmb_le'
  have hfin_sup : ∀ (n : ℕ) (ω : ULift (ℕ → ℝ)),
      (∀ j ∈ Finset.range (n + 1), ω.down j ∈ Y) →
      ∃ α : I, ∀ j ∈ Finset.range (n + 1), ω.down j ∈ C α := by
    intro n ω h
    have hfin : ∀ j ∈ Finset.range (n + 1), ∃ α : I, ω.down j ∈ C α :=
      fun j hj => mem_iUnion.mp (h j hj)
    choose f hf using hfin
    let Sidx : Finset I := (Finset.range (n + 1)).attach.image fun j => f j.1 j.2
    have hne : Sidx.Nonempty := ⟨f 0 (Finset.mem_range.mpr (Nat.succ_pos n)),
      Finset.mem_image.mpr ⟨⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩, Finset.mem_attach _ _, rfl⟩⟩
    refine ⟨Sidx.max' hne, fun j hj => ?_⟩
    exact hC_mono (Finset.le_max' Sidx (f j hj)
      (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩)) (hf j hj)
  let g_hat : ℕ → ULift (ℕ → ℝ) → ((Fin 1 → ℝ) → ℝ) := fun n ω =>
    @dite _ (∀ j ∈ Finset.range (n + 1), ω.down j ∈ Y) (Classical.propDecidable _)
      (fun h => ind12 (C (Classical.choose (hfin_sup n ω h))))
      (fun _ => fun _ => (1 : ℝ))
  have hg_hat_erm : ∀ n ω, g_hat n ω ∈ G n ∧ ∀ g ∈ G n,
      empRiskMAPE (n + 1) Z ω (g_hat n ω) ≤ empRiskMAPE (n + 1) Z ω g := by
    intro n ω
    by_cases h : ∀ j ∈ Finset.range (n + 1), ω.down j ∈ Y
    · have heq : g_hat n ω = ind12 (C (Classical.choose (hfin_sup n ω h))) := by
        dsimp only [g_hat]; exact dite_eq_left h
      rw [heq]
      have hα := Classical.choose_spec (hfin_sup n ω h)
      refine ⟨Or.inl (Or.inl ⟨_, rfl⟩), fun g _ => ?_⟩
      have h0 : empRiskMAPE (n + 1) Z ω (ind12 (C (Classical.choose (hfin_sup n ω h)))) = 0 := by
        unfold empRiskMAPE
        have hs : ∑ j ∈ Finset.range (n + 1),
            lMAPE (ind12 (C (Classical.choose (hfin_sup n ω h))) (Z j ω).1) (Z j ω).2 = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [ind12_of_mem (hα j hj)]
          simp [Z, lMAPE]
        rw [hs, mul_zero]
      rw [h0]
      exact bot_le
    · have heq : g_hat n ω = fun _ => (1 : ℝ) := by
        dsimp only [g_hat]; exact dite_eq_right h
      rw [heq]
      refine ⟨Or.inl (Or.inr rfl), fun g _ => ?_⟩
      have h0 : empRiskMAPE (n + 1) Z ω (fun _ => (1 : ℝ)) = 0 := by
        unfold empRiskMAPE
        simp [Z, lMAPE]
      rw [h0]
      exact bot_le
  have hres := hclaim 1 1 (by norm_num) (ULift (ℕ → ℝ)) P Z hZ_meas hZ_indep hZ_ident hZ_YL
    G hG_meas hG_mono hG_approx hG_vc_fin hG_exists_bdd hlim1 hlim2 g_hat hg_hat_erm
  have hopt : optRiskMAPE P (Z 0) = 0 := by
    refine le_antisymm ?_ bot_le
    have h1 : riskMAPE P (Z 0) (fun _ => (1 : ℝ)) = 0 := by
      unfold riskMAPE
      simp [Z, lMAPE]
    exact (iInf₂_le (fun _ : Fin 1 → ℝ => (1 : ℝ)) measurable_const).trans_eq h1
  rw [hopt] at hres
  have hrisk_one : ∀ ω : ULift (ℕ → ℝ), (∀ i, ω.down i ∈ Y) →
      ∀ n, riskMAPE P (Z 0) (g_hat n ω) = 1 := by
    intro ω hω n
    have h : ∀ j ∈ Finset.range (n + 1), ω.down j ∈ Y := fun j _ => hω j
    have heq : g_hat n ω = ind12 (C (Classical.choose (hfin_sup n ω h))) := by
      dsimp only [g_hat]; exact dite_eq_left h
    rw [heq]
    let α := Classical.choose (hfin_sup n ω h)
    unfold riskMAPE
    have hfun : ∀ t : ℝ, lMAPE (ind12 (C α) (fun _ => t)) 1 =
        (C α)ᶜ.indicator (fun _ => (1 : ENNReal)) t := by
      intro t
      by_cases ht : t ∈ C α
      · rw [ind12_of_mem ht]; simp [ht, lMAPE]
      · rw [ind12_of_notMem ht]; simp [ht, lMAPE]; norm_num
    have hl : (∫⁻ ω', lMAPE (ind12 (C α) (Z 0 ω').1) (Z 0 ω').2 ∂P) =
        ∫⁻ t, (C α)ᶜ.indicator (fun _ => (1 : ENNReal)) t ∂μ := by
      have hm0 : Measurable (fun ω' : ULift (ℕ → ℝ) => ω'.down 0) :=
        (measurable_pi_apply 0).comp hdown_meas
      have hmap := lintegral_map (μ := P)
        (measurable_const.indicator (hC_meas α).compl : Measurable ((C α)ᶜ.indicator fun _ : ℝ => (1 : ENNReal))) hm0
      rw [hev_map 0] at hmap
      rw [hmap]
      refine lintegral_congr fun ω' => ?_
      exact hfun (ω'.down 0)
    rw [hl, lintegral_indicator_const (hC_meas α).compl, one_mul,
      (prob_compl_eq_one_iff (hC_meas α)).mpr (hμ_C α)]
  let bad : Set (ULift (ℕ → ℝ)) := {ω | ¬ Tendsto (fun n => riskMAPE P (Z 0) (g_hat n ω)) atTop (nhds 0)}
  have hbad_zero : P bad = 0 := ae_iff.mp hres
  have hsub_bad : ULift.up '' {s : ℕ → ℝ | ∀ i, s i ∈ Y} ⊆ bad := by
    rintro _ ⟨s, hs, rfl⟩ htend
    have h1 : Tendsto (fun _ : ℕ => (1 : ENNReal)) atTop (nhds 0) :=
      htend.congr (fun n => hrisk_one (ULift.up s) hs n)
    have h10 : (1 : ENNReal) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
    exact one_ne_zero h10
  have hfull : P (ULift.up '' {s : ℕ → ℝ | ∀ i, s i ∈ Y}) = 1 := by
    have hpre : ∀ ω : ℕ → ℝ, (∀ i, ω i ∈ Y) →
        ω ∈ ULift.up ⁻¹' toMeasurable P (ULift.up '' {s : ℕ → ℝ | ∀ i, s i ∈ Y}) :=
      fun s hs => subset_toMeasurable _ _ ⟨s, hs, rfl⟩
    rw [← measure_toMeasurable (ULift.up '' {s : ℕ → ℝ | ∀ i, s i ∈ Y})]
    change (P0.map ULift.up) _ = 1
    rw [Measure.map_apply hup_meas (measurableSet_toMeasurable _ _)]
    exact full_outer_pi μ Y hμ_Y _ hpre
  have h1 : (1 : ENNReal) = 0 := by
    have := (measure_mono hsub_bad).trans_eq hbad_zero
    rw [hfull] at this
    exact le_antisymm this bot_le
  exact one_ne_zero h1

end Sub.S8861
