import Mathlib
import Audit.A3307
import Audit.A3307s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s12

theorem solution : Audit.A3307.claim_12 ↔ Audit.A3307s12.claim_1 := by
  let toP : ℕ → ℕ+ := fun n => ⟨n + 1, Nat.succ_pos n⟩
  let toN : ℕ+ → ℕ := fun k => k.1 - 1
  have h_toN_toP : ∀ n : ℕ, toN (toP n) = n := fun n => Nat.add_sub_cancel n 1
  have h_toP_toN : ∀ k : ℕ+, toP (toN k) = k := fun k => Subtype.ext (Nat.sub_add_cancel k.2)
  have h_toP_inj : Function.Injective toP := fun a b h => by
    have h' := congrArg toN h
    rw [h_toN_toP, h_toN_toP] at h'
    exact h'
  have h_toN_inj : Function.Injective toN := fun a b h => by
    have h' := congrArg toP h
    rw [h_toP_toN, h_toP_toN] at h'
    exact h'
  have h_toP_add : ∀ n m : ℕ, ∀ hm : 0 < m, toP (n + m) = toP n + ⟨m, hm⟩ :=
    fun n m hm => Subtype.ext (Nat.add_right_comm n m 1)
  have h_toN_add : ∀ k m : ℕ+, toN (k + m) = toN k + m.1 := fun k m => by
    change (k.1 + m.1) - 1 = (k.1 - 1) + m.1
    rw [Nat.add_comm k.1 m.1, Nat.add_sub_assoc k.2, Nat.add_comm]
  have h_fol_of_isFolner : ∀ Φ : ℕ → Finset ℕ,
      Audit.A3307s12.isFolner Φ → Audit.A3307.fol (fun i => (Φ i).image toP) := by
    intro Φ hΦ
    refine ⟨fun i => (hΦ.1 i).image toP, fun mp => ?_⟩
    refine (hΦ.2 mp.1).congr fun i => ?_
    dsimp only
    rw [Audit.A3307.gapSet]
    refine congrArg₂ (· / ·) (congrArg (fun k : ℕ => (k : ℝ)) ?_) (congrArg (fun k : ℕ => (k : ℝ)) ?_)
    · rw [← Finset.card_image_of_injective _ h_toP_inj]
      refine congrArg Finset.card ?_
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨n, ⟨⟨m, hm, rfl⟩, hn2⟩ | ⟨hn1, hn2⟩, rfl⟩
        · refine Or.inr ⟨⟨toP m, ⟨m, hm, rfl⟩, (h_toP_add m mp.1 mp.2).symm⟩, ?_⟩
          rintro ⟨k, hk, heq⟩
          exact hn2 (h_toP_inj heq ▸ hk)
        · refine Or.inl ⟨⟨n, hn1, rfl⟩, ?_⟩
          rintro ⟨a, ⟨m, hm, rfl⟩, heq⟩
          exact hn2 ⟨m, hm, h_toP_inj ((h_toP_add m mp.1 mp.2).trans heq)⟩
      · rintro (⟨⟨n, hn, rfl⟩, hnx⟩ | ⟨⟨a, ⟨m, hm, rfl⟩, rfl⟩, hnx⟩)
        · refine ⟨n, Or.inr ⟨hn, ?_⟩, rfl⟩
          rintro ⟨m, hm, rfl⟩
          exact hnx ⟨toP m, ⟨m, hm, rfl⟩, (h_toP_add m mp.1 mp.2).symm⟩
        · refine ⟨m + mp.1, Or.inl ⟨⟨m, hm, rfl⟩, ?_⟩, h_toP_add m mp.1 mp.2⟩
          intro hm'
          exact hnx ⟨m + mp.1, hm', h_toP_add m mp.1 mp.2⟩
    · exact (Finset.card_image_of_injective _ h_toP_inj).symm
  have h_isFolner_of_fol : ∀ F : ℕ → Finset ℕ+,
      Audit.A3307.fol F → Audit.A3307s12.isFolner (fun i => (F i).image toN) := by
    intro F hF
    refine ⟨fun i => (hF.1 i).image toN, fun m => ?_⟩
    by_cases hm : m = 0
    · subst hm
      have hzero : (fun i =>
          let S := (F i).image toN
          let T := S.image (fun n => n + 0)
          (((T \ S) ∪ (S \ T)).card : ℝ) / (S.card : ℝ)) = fun _ => (0 : ℝ) := by
        funext i
        dsimp only
        have hS : ((F i).image toN).image (fun n => n + 0) = (F i).image toN := by
          ext x
          simp only [Finset.mem_image, Nat.add_zero]
          exact ⟨fun ⟨n, hn, h⟩ => h ▸ hn, fun hx => ⟨x, hx, rfl⟩⟩
        rw [hS, Finset.sdiff_self, Finset.union_empty, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [hzero]
      exact tendsto_const_nhds
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      let mp : ℕ+ := ⟨m, hm_pos⟩
      refine (hF.2 mp).congr fun i => ?_
      dsimp only
      rw [Audit.A3307.gapSet]
      refine congrArg₂ (· / ·) (congrArg (fun k : ℕ => (k : ℝ)) ?_) (congrArg (fun k : ℕ => (k : ℝ)) ?_)
      · rw [← Finset.card_image_of_injective _ h_toN_inj]
        refine congrArg Finset.card ?_
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
        constructor
        · rintro ⟨k, ⟨hk1, hk2⟩ | ⟨⟨a, ha, rfl⟩, hk2⟩, rfl⟩
          · refine Or.inr ⟨⟨k, hk1, rfl⟩, ?_⟩
            rintro ⟨b, ⟨a, ha, rfl⟩, heq⟩
            exact hk2 ⟨a, ha, h_toN_inj ((h_toN_add a mp).trans heq)⟩
          · refine Or.inl ⟨⟨toN a, ⟨a, ha, rfl⟩, (h_toN_add a mp).symm⟩, ?_⟩
            rintro ⟨b, hb, heq⟩
            exact hk2 (h_toN_inj heq ▸ hb)
        · rintro (⟨⟨b, ⟨a, ha, rfl⟩, rfl⟩, hx⟩ | ⟨⟨k, hk, rfl⟩, hx⟩)
          · refine ⟨a + mp, Or.inr ⟨⟨a, ha, rfl⟩, ?_⟩, h_toN_add a mp⟩
            intro hmem
            exact hx ⟨a + mp, hmem, h_toN_add a mp⟩
          · refine ⟨k, Or.inl ⟨hk, ?_⟩, rfl⟩
            rintro ⟨a, ha, rfl⟩
            exact hx ⟨toN a, ⟨a, ha, rfl⟩, (h_toN_add a mp).symm⟩
      · exact (Finset.card_image_of_injective _ h_toN_inj).symm
  have h_energy_toP : ∀ (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (i : ℕ),
      Audit.A3307.energy (fun k => (Φ k).image toP) (fun p => f (toN p)) i =
      Audit.A3307s12.avgSq Φ f i := by
    intro Φ f i
    change (Finset.sum ((Φ i).image toP) (fun p => ‖f (toN p)‖ ^ 2)) / (((Φ i).image toP).card : ℝ) =
      (Finset.sum (Φ i) (fun n => ‖f n‖ ^ 2)) / ((Φ i).card : ℝ)
    rw [Finset.sum_image (fun a _ b _ h => h_toP_inj h), Finset.card_image_of_injective _ h_toP_inj]
    simp only [h_toN_toP]
  have h_energy_toN : ∀ (F : ℕ → Finset ℕ+) (f : ℕ+ → ℂ) (i : ℕ),
      Audit.A3307s12.avgSq (fun k => (F k).image toN) (fun n => f (toP n)) i =
      Audit.A3307.energy F f i := by
    intro F f i
    change (Finset.sum ((F i).image toN) (fun n => ‖f (toP n)‖ ^ 2)) / (((F i).image toN).card : ℝ) =
      (Finset.sum (F i) (fun p => ‖f p‖ ^ 2)) / ((F i).card : ℝ)
    rw [Finset.sum_image (fun a _ b _ h => h_toN_inj h), Finset.card_image_of_injective _ h_toN_inj]
    simp only [h_toP_toN]
  have h_avgSq_nn : ∀ (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (i : ℕ),
      0 ≤ Audit.A3307s12.avgSq Φ f i :=
    fun Φ f i => div_nonneg (Finset.sum_nonneg fun n _ => sq_nonneg _) (Nat.cast_nonneg _)
  have h_memL2_sub : ∀ (Φ : ℕ → Finset ℕ) (g h : ℕ → ℂ),
      Audit.A3307s12.memL2 Φ g → Audit.A3307s12.memL2 Φ h →
      Audit.A3307s12.memL2 Φ (fun n => g n - h n) := by
    intro Φ g h ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
    refine ⟨2 * C₁ + 2 * C₂, (hC₁.and hC₂).mono fun i ⟨hi₁, hi₂⟩ => ?_⟩
    have hpt : ∀ n : ℕ, ‖g n - h n‖ ^ 2 ≤ 2 * ‖g n‖ ^ 2 + 2 * ‖h n‖ ^ 2 := fun n => by
      have h1 : ‖g n - h n‖ ≤ ‖g n‖ + ‖h n‖ := norm_sub_le (g n) (h n)
      have hsq1 : ‖g n - h n‖ ^ 2 ≤ (‖g n‖ + ‖h n‖) ^ 2 := by
        rw [sq, sq]
        exact mul_le_mul h1 h1 (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have hid : 2 * ‖g n‖ ^ 2 + 2 * ‖h n‖ ^ 2 - (‖g n‖ + ‖h n‖) ^ 2 = (‖g n‖ - ‖h n‖) ^ 2 := by
        ring
      have hpos : 0 ≤ 2 * ‖g n‖ ^ 2 + 2 * ‖h n‖ ^ 2 - (‖g n‖ + ‖h n‖) ^ 2 := by
        rw [hid]
        exact sq_nonneg _
      have hsq2 : (‖g n‖ + ‖h n‖) ^ 2 ≤ 2 * ‖g n‖ ^ 2 + 2 * ‖h n‖ ^ 2 := by
        linarith only [hpos]
      exact hsq1.trans hsq2
    have hsum : Finset.sum (Φ i) (fun n => ‖g n - h n‖ ^ 2) ≤
        2 * Finset.sum (Φ i) (fun n => ‖g n‖ ^ 2) +
        2 * Finset.sum (Φ i) (fun n => ‖h n‖ ^ 2) := by
      calc Finset.sum (Φ i) (fun n => ‖g n - h n‖ ^ 2)
          ≤ Finset.sum (Φ i) (fun n => 2 * ‖g n‖ ^ 2 + 2 * ‖h n‖ ^ 2) :=
            Finset.sum_le_sum fun n _ => hpt n
        _ = 2 * Finset.sum (Φ i) (fun n => ‖g n‖ ^ 2) +
            2 * Finset.sum (Φ i) (fun n => ‖h n‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change Finset.sum (Φ i) (fun n => ‖g n - h n‖ ^ 2) / ((Φ i).card : ℝ) ≤ 2 * C₁ + 2 * C₂
    have hdiv : Finset.sum (Φ i) (fun n => ‖g n - h n‖ ^ 2) / ((Φ i).card : ℝ) ≤
        2 * (Finset.sum (Φ i) (fun n => ‖g n‖ ^ 2) / ((Φ i).card : ℝ)) +
        2 * (Finset.sum (Φ i) (fun n => ‖h n‖ ^ 2) / ((Φ i).card : ℝ)) := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    have hi₁' : Finset.sum (Φ i) (fun n => ‖g n‖ ^ 2) / ((Φ i).card : ℝ) ≤ C₁ := hi₁
    have hi₂' : Finset.sum (Φ i) (fun n => ‖h n‖ ^ 2) / ((Φ i).card : ℝ) ≤ C₂ := hi₂
    linarith only [hdiv, hi₁', hi₂']
  have h_sn_bdd_iff : ∀ (u : ℕ → ℝ), (∀ i, 0 ≤ u i) →
      (Filter.limsup (fun i => ENNReal.ofReal (Real.sqrt (u i))) Filter.atTop < ⊤ ↔
       ∃ C : ℝ, ∀ᶠ i in Filter.atTop, u i ≤ C) := by
    intro u hu_nn
    constructor
    · intro hlt
      let M : ENNReal := Filter.limsup (fun i => ENNReal.ofReal (Real.sqrt (u i))) Filter.atTop
      have hM_lt : M < ⊤ := hlt
      have hM_nn : 0 ≤ M.toReal := ENNReal.toReal_nonneg
      have ht_pos : 0 < M.toReal + 1 := by linarith only [hM_nn]
      have hM_lt' : ENNReal.ofReal M.toReal < ENNReal.ofReal (M.toReal + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr (by linarith only [])
      rw [ENNReal.ofReal_toReal (ne_top_of_lt hM_lt)] at hM_lt'
      have hs_lt : sInf {a : ENNReal | ∀ᶠ i in Filter.atTop, ENNReal.ofReal (Real.sqrt (u i)) ≤ a} <
          ENNReal.ofReal (M.toReal + 1) := by
        rwa [← Filter.limsup_eq]
      obtain ⟨b, hb, hb_lt⟩ := sInf_lt_iff.mp hs_lt
      refine ⟨(M.toReal + 1) ^ 2, hb.mono fun i hi => ?_⟩
      have hsr_lt : Real.sqrt (u i) < M.toReal + 1 :=
        (ENNReal.ofReal_lt_ofReal_iff ht_pos).mp (lt_of_le_of_lt hi hb_lt)
      rw [← Real.sq_sqrt (hu_nn i), sq, sq]
      exact mul_le_mul hsr_lt.le hsr_lt.le (Real.sqrt_nonneg _) ht_pos.le
    · rintro ⟨C, hC⟩
      have hle : Filter.limsup (fun i => ENNReal.ofReal (Real.sqrt (u i))) Filter.atTop ≤
          ENNReal.ofReal (Real.sqrt C) := by
        rw [Filter.limsup_eq]
        exact sInf_le (hC.mono fun i hi => ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hi))
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have h_sn_eq_of_bdd : ∀ (u : ℕ → ℝ), (∀ i, 0 ≤ u i) →
      (∃ C : ℝ, ∀ᶠ i in Filter.atTop, u i ≤ C) →
      Filter.limsup (fun i => ENNReal.ofReal (Real.sqrt (u i))) Filter.atTop =
      ENNReal.ofReal (Real.sqrt (Filter.limsup u Filter.atTop)) := by
    intro u hu_nn ⟨C, hC⟩
    let L : ℝ := Filter.limsup u Filter.atTop
    let M : ENNReal := Filter.limsup (fun i => ENNReal.ofReal (Real.sqrt (u i))) Filter.atTop
    have hL_ne : ({a : ℝ | ∀ᶠ i in Filter.atTop, u i ≤ a}).Nonempty := ⟨C, hC⟩
    have hL_bdd : BddBelow {a : ℝ | ∀ᶠ i in Filter.atTop, u i ≤ a} :=
      ⟨0, fun a ha => by
        obtain ⟨i, hi⟩ := ha.exists
        exact (hu_nn i).trans hi⟩
    have hM_lt_top : M < ⊤ := (h_sn_bdd_iff u hu_nn).mpr ⟨C, hC⟩
    have hM_nn : 0 ≤ M.toReal := ENNReal.toReal_nonneg
    have hM_sq_le : M.toReal ^ 2 ≤ L := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have hlt : sInf {a : ℝ | ∀ᶠ i in Filter.atTop, u i ≤ a} < L + ε := by
        rw [← Filter.limsup_eq]
        exact lt_add_of_pos_right L hε
      obtain ⟨a, ha, ha_lt⟩ := exists_lt_of_csInf_lt hL_ne hlt
      have ha_nn : 0 ≤ a := by
        obtain ⟨i, hi⟩ := ha.exists
        exact (hu_nn i).trans hi
      have hM_le_a : M ≤ ENNReal.ofReal (Real.sqrt a) := by
        change Filter.limsup (fun i => ENNReal.ofReal (Real.sqrt (u i))) Filter.atTop ≤ _
        rw [Filter.limsup_eq]
        exact sInf_le (ha.mono fun i hi => ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hi))
      have htoReal_le : M.toReal ≤ Real.sqrt a :=
        ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg a) hM_le_a
      have hsq : M.toReal ^ 2 ≤ a := by
        rw [← Real.sq_sqrt ha_nn, sq, sq]
        exact mul_le_mul htoReal_le htoReal_le hM_nn (Real.sqrt_nonneg a)
      exact lt_of_le_of_lt hsq ha_lt
    have h_sqrt_le : Real.sqrt L ≤ M.toReal := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have ht_pos : 0 < M.toReal + ε := by linarith only [hM_nn, hε]
      have hM_lt' : ENNReal.ofReal M.toReal < ENNReal.ofReal (M.toReal + ε) :=
        (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr (by linarith only [hε])
      rw [ENNReal.ofReal_toReal (ne_top_of_lt hM_lt_top)] at hM_lt'
      have hs_lt : sInf {a : ENNReal | ∀ᶠ i in Filter.atTop, ENNReal.ofReal (Real.sqrt (u i)) ≤ a} <
          ENNReal.ofReal (M.toReal + ε) := by
        rwa [← Filter.limsup_eq]
      obtain ⟨b, hb, hb_lt⟩ := sInf_lt_iff.mp hs_lt
      have hu_le : ∀ᶠ i in Filter.atTop, u i ≤ (M.toReal + ε) ^ 2 := by
        refine hb.mono fun i hi => ?_
        have hsr_lt : Real.sqrt (u i) < M.toReal + ε :=
          (ENNReal.ofReal_lt_ofReal_iff ht_pos).mp (lt_of_le_of_lt hi hb_lt)
        rw [← Real.sq_sqrt (hu_nn i), sq, sq]
        exact mul_le_mul hsr_lt.le hsr_lt.le (Real.sqrt_nonneg _) ht_pos.le
      have hL_le : L ≤ (M.toReal + ε) ^ 2 := by
        change Filter.limsup u Filter.atTop ≤ _
        rw [Filter.limsup_eq]
        exact csInf_le hL_bdd hu_le
      exact Real.sqrt_le_iff.mpr ⟨ht_pos.le, hL_le⟩
    have hM_toReal : M.toReal = Real.sqrt L :=
      le_antisymm (Real.le_sqrt_of_sq_le hM_sq_le) h_sqrt_le
    change M = ENNReal.ofReal (Real.sqrt L)
    rw [← hM_toReal, ENNReal.ofReal_toReal (ne_top_of_lt hM_lt_top)]
  constructor
  · intro h Φ hΦ hmono f hf hcauchy
    let F : ℕ → Finset ℕ+ := fun i => (Φ i).image toP
    let f' : ℕ → ℕ+ → ℂ := fun j p => f j (toN p)
    have hF : Audit.A3307.fol F := h_fol_of_isFolner Φ hΦ
    have hFmono : ∀ n, F n ⊆ F (n + 1) := fun n => Finset.image_subset_image (hmono n)
    have hf' : Audit.A3307.seqC F f' := by
      refine ⟨fun j => ?_, fun ε hε => ?_⟩
      · change Filter.limsup (fun i => ENNReal.ofReal (Real.sqrt (Audit.A3307.energy F (f' j) i))) Filter.atTop < ⊤
        rw [show Audit.A3307.energy F (f' j) = Audit.A3307s12.avgSq Φ (f j) from funext (h_energy_toP Φ (f j))]
        exact (h_sn_bdd_iff _ (h_avgSq_nn Φ (f j))).mpr (hf j)
      · obtain ⟨M, hM⟩ := hcauchy ε hε
        refine ⟨M, fun m hm n hn => ?_⟩
        change Filter.limsup (fun i => ENNReal.ofReal (Real.sqrt (Audit.A3307.energy F (fun p => f m (toN p) - f n (toN p)) i))) Filter.atTop ≤ ENNReal.ofReal ε
        rw [show Audit.A3307.energy F (fun p => f m (toN p) - f n (toN p)) =
            Audit.A3307s12.avgSq Φ (fun k => f m k - f n k) from funext (h_energy_toP Φ (fun k => f m k - f n k))]
        rw [h_sn_eq_of_bdd _ (h_avgSq_nn Φ _) (h_memL2_sub Φ (f m) (f n) (hf m) (hf n))]
        exact ENNReal.ofReal_le_ofReal (hM n m hn hm)
    obtain ⟨v, hv_inL, hv_tend⟩ := h F hF hFmono f' hf'
    let g : ℕ → ℂ := fun n => v (toP n)
    have h_energy_v : Audit.A3307.energy F v = Audit.A3307s12.avgSq Φ g :=
      funext fun i => by
        rw [← h_energy_toP Φ g i]
        exact congrArg (fun x => Audit.A3307.energy F x i) (funext fun p => by
          change v p = v (toP (toN p))
          rw [h_toP_toN])
    have h_energy_sub : ∀ j, Audit.A3307.energy F (v - f' j) =
        Audit.A3307s12.avgSq Φ (fun k => g k - f j k) := fun j =>
      funext fun i => by
        rw [← h_energy_toP Φ (fun k => g k - f j k) i]
        exact congrArg (fun x => Audit.A3307.energy F x i) (funext fun p => by
          change v p - f j (toN p) = v (toP (toN p)) - f j (toN p)
          rw [h_toP_toN])
    have hg_memL2 : Audit.A3307s12.memL2 Φ g := by
      change Filter.limsup (fun i => ENNReal.ofReal (Real.sqrt (Audit.A3307.energy F v i))) Filter.atTop < ⊤ at hv_inL
      rw [h_energy_v] at hv_inL
      exact (h_sn_bdd_iff _ (h_avgSq_nn Φ g)).mp hv_inL
    have hg_tend : Filter.Tendsto (fun j => Audit.A3307s12.l2Norm Φ (fun k => g k - f j k)) Filter.atTop (nhds 0) := by
      have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hv_tend
      rw [ENNReal.toReal_zero] at ht
      refine ht.congr fun j => ?_
      change (Filter.limsup (fun i => ENNReal.ofReal (Real.sqrt (Audit.A3307.energy F (v - f' j) i))) Filter.atTop).toReal =
        Real.sqrt (Filter.limsup (Audit.A3307s12.avgSq Φ (fun k => g k - f j k)) Filter.atTop)
      rw [h_energy_sub j, h_sn_eq_of_bdd _ (h_avgSq_nn Φ _) (h_memL2_sub Φ g (f j) hg_memL2 (hf j)),
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    exact ⟨g, hg_memL2, hg_tend⟩
  · intro h F hF hmono f ⟨hf_inL, hf_cauchy⟩
    let Φ : ℕ → Finset ℕ := fun i => (F i).image toN
    let f' : ℕ → ℕ → ℂ := fun j n => f j (toP n)
    have hΦ : Audit.A3307s12.isFolner Φ := h_isFolner_of_fol F hF
    have hΦmono : ∀ N, Φ N ⊆ Φ (N + 1) := fun N => Finset.image_subset_image (hmono N)
    have hf' : ∀ j, Audit.A3307s12.memL2 Φ (f' j) := fun j => by
      refine (h_sn_bdd_iff _ (h_avgSq_nn Φ (f' j))).mp ?_
      rw [show Audit.A3307s12.avgSq Φ (f' j) = Audit.A3307.energy F (f j) from funext (h_energy_toN F (f j))]
      exact hf_inL j
    have hcauchy : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ j k : ℕ, M ≤ j → M ≤ k →
        Audit.A3307s12.l2Norm Φ (fun n => f' k n - f' j n) ≤ ε := by
      intro ε hε
      obtain ⟨M, hM⟩ := hf_cauchy ε hε
      refine ⟨M, fun j k hj hk => ?_⟩
      have hle := hM k hk j hj
      change Filter.limsup (fun i => ENNReal.ofReal (Real.sqrt (Audit.A3307.energy F (f k - f j) i))) Filter.atTop ≤ ENNReal.ofReal ε at hle
      have h_eq_e : Audit.A3307.energy F (f k - f j) =
          Audit.A3307s12.avgSq Φ (fun n => f' k n - f' j n) :=
        (funext (h_energy_toN F (f k - f j))).symm
      rw [h_eq_e, h_sn_eq_of_bdd _ (h_avgSq_nn Φ _) (h_memL2_sub Φ (f' k) (f' j) (hf' k) (hf' j))] at hle
      exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp hle
    obtain ⟨g, hg_memL2, hg_tend⟩ := h Φ hΦ hΦmono f' hf' hcauchy
    let v : ℕ+ → ℂ := fun p => g (toN p)
    have h_energy_v : Audit.A3307s12.avgSq Φ g = Audit.A3307.energy F v :=
      funext fun i => by
        rw [← h_energy_toN F v i]
        exact congrArg (fun x => Audit.A3307s12.avgSq Φ x i) (funext fun n => by
          change g n = g (toN (toP n))
          rw [h_toN_toP])
    have h_energy_sub : ∀ j, Audit.A3307s12.avgSq Φ (fun n => g n - f' j n) =
        Audit.A3307.energy F (v - f j) := fun j =>
      funext fun i => by
        rw [← h_energy_toN F (v - f j) i]
        exact congrArg (fun x => Audit.A3307s12.avgSq Φ x i) (funext fun n => by
          change g n - f j (toP n) = g (toN (toP n)) - f j (toP n)
          rw [h_toN_toP])
    have hv_inL : Audit.A3307.inL F v := by
      change Filter.limsup (fun i => ENNReal.ofReal (Real.sqrt (Audit.A3307.energy F v i))) Filter.atTop < ⊤
      rw [← h_energy_v]
      exact (h_sn_bdd_iff _ (h_avgSq_nn Φ g)).mpr hg_memL2
    have hv_tend : Filter.Tendsto (fun j => Audit.A3307.sn F (v - f j)) Filter.atTop (nhds 0) := by
      have ht := (ENNReal.continuous_ofReal.tendsto 0).comp hg_tend
      rw [ENNReal.ofReal_zero] at ht
      refine ht.congr fun j => ?_
      change ENNReal.ofReal (Real.sqrt (Filter.limsup (Audit.A3307s12.avgSq Φ (fun n => g n - f' j n)) Filter.atTop)) =
        Filter.limsup (fun i => ENNReal.ofReal (Real.sqrt (Audit.A3307.energy F (v - f j) i))) Filter.atTop
      rw [← h_energy_sub j, h_sn_eq_of_bdd _ (h_avgSq_nn Φ _) (h_memL2_sub Φ g (f' j) hg_memL2 (hf' j))]
    exact ⟨v, hv_inL, hv_tend⟩

end Sub.S3307s12
