import Mathlib
import Audit.A2790

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6470

/-
  Proof of Audit.A2790.claim_1 (arXiv:math/0501313v2, Tao-Vu 2005):
  Singularity probability of random n x n Bernoulli (+-1) matrices is at most (3/4 + eps)^n.
-/

/- ============================================================
   Part 1: Odlyzko, Rank Reduction, Sperner, and Regime 2 Bound
   ============================================================ -/

open Classical in
lemma mem_combGrassmannian_iff {n p k : ℕ} [Fact p.Prime]
    {V : Submodule (ZMod p) (Fin n → ZMod p)} :
    V ∈ Audit.A2790.combGrassmannian n p k ↔
      Audit.A2790.isNonTrivialHyperplane n p V ∧
      (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - 1 / (n : ℝ)) <
        (((Audit.A2790.pmCube n p).filter (· ∈ V)).card : ℝ) ∧
      (((Audit.A2790.pmCube n p).filter (· ∈ V)).card : ℝ) ≤
        (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) := by
  unfold Audit.A2790.combGrassmannian
  rw [Set.Finite.mem_toFinset]
  rfl

lemma zmod_one_ne_neg_one {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    (1 : ZMod p) ≠ (-1 : ZMod p) := by
  intro heq
  have h2 : (2 : ZMod p) = 0 := by
    have h1 : (1 : ZMod p) - (-1 : ZMod p) = 0 := sub_eq_zero.mpr heq
    rw [sub_neg_eq_add, one_add_one_eq_two] at h1
    exact h1
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

lemma signVec_injective {n p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    Function.Injective (Audit.A2790.signVec (n := n) (p := p)) := by
  intro b₁ b₂ h
  funext i
  have hi := congrFun h i
  unfold Audit.A2790.signVec at hi
  have h1ne := zmod_one_ne_neg_one hp3
  cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp [h1, h2] at hi ⊢
  · exact absurd hi.symm h1ne
  · exact absurd hi h1ne

open Classical in
lemma odlyzko_zmod {n p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (W : Submodule (ZMod p) (Fin n → ZMod p)) :
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun b => Audit.A2790.signVec b ∈ W)).card ≤
      2 ^ Module.finrank (ZMod p) W := by
  classical
  let P : Finset (Fin n) → Prop := fun I =>
    ∀ w : Fin n → ZMod p, w ∈ W → (∀ i ∈ I, w i = 0) → w = 0
  have hP_univ : P Finset.univ := by
    intro w _ hw; funext i; exact hw i (Finset.mem_univ i)
  let valid := (Finset.univ : Finset (Finset (Fin n))).filter P
  have hvalid_ne : valid.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_univ⟩⟩
  obtain ⟨I, hI_mem, hI_min⟩ := Finset.exists_min_image valid Finset.card hvalid_ne
  have hIP : P I := (Finset.mem_filter.mp hI_mem).2
  have hcard_le : I.card ≤ Module.finrank (ZMod p) W := by
    have hex : ∀ i ∈ I, ∃ w : W, w.val i ≠ 0 ∧ ∀ j ∈ I, j ≠ i → w.val j = 0 := by
      intro i hi
      have hnotP : ¬ P (I.erase i) := by
        intro hP'
        have hmem' : I.erase i ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP'⟩
        have hle := hI_min (I.erase i) hmem'
        have hlt : (I.erase i).card < I.card := Finset.card_erase_lt_of_mem hi
        omega
      dsimp only [P] at hnotP
      push Not at hnotP
      obtain ⟨w, hwW, hw_erase, hw_ne⟩ := hnotP
      refine ⟨⟨w, hwW⟩, ?_, fun j hj hji => hw_erase j (Finset.mem_erase.mpr ⟨hji, hj⟩)⟩
      intro hwi
      apply hw_ne
      refine hIP w hwW fun j hj => ?_
      by_cases hji : j = i
      · subst hji; exact hwi
      · exact hw_erase j (Finset.mem_erase.mpr ⟨hji, hj⟩)
    choose w hw using hex
    have hli : LinearIndependent (ZMod p) (fun i : {i // i ∈ I} => w i.val i.property) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h0 := congrFun (congrArg Subtype.val hc) j.val
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at h0
      rw [Finset.sum_eq_single j] at h0
      · exact (mul_eq_zero.mp h0).resolve_right (hw j.val j.property).1
      · intro k _ hkj
        have hne : j.val ≠ k.val := fun h => hkj (Subtype.ext h.symm)
        rw [(hw k.val k.property).2 j.val j.property hne, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hle := hli.fintype_card_le_finrank
    simpa [Fintype.card_coe] using hle
  have hrestrict_inj : Set.InjOn (fun (b : Fin n → Bool) (i : {i // i ∈ I}) => b i.val)
      (((Finset.univ : Finset (Fin n → Bool)).filter (fun b => Audit.A2790.signVec b ∈ W)) : Set (Fin n → Bool)) := by
    intro b₁ hb₁ b₂ hb₂ heq
    have hw1 : Audit.A2790.signVec (p := p) b₁ ∈ W := (Finset.mem_filter.mp hb₁).2
    have hw2 : Audit.A2790.signVec (p := p) b₂ ∈ W := (Finset.mem_filter.mp hb₂).2
    have hdiff : Audit.A2790.signVec (p := p) b₁ - Audit.A2790.signVec (p := p) b₂ = 0 := by
      refine hIP _ (W.sub_mem hw1 hw2) fun i hi => ?_
      have hbi : b₁ i = b₂ i := congrFun heq ⟨i, hi⟩
      simp [Audit.A2790.signVec, hbi]
    exact signVec_injective hp3 (sub_eq_zero.mp hdiff)
  have hle1 : ((Finset.univ : Finset (Fin n → Bool)).filter (fun b => Audit.A2790.signVec b ∈ W)).card ≤
      (Finset.univ : Finset ({i // i ∈ I} → Bool)).card :=
    Finset.card_le_card_of_injOn (fun b i => b i.val) (fun _ _ => Finset.mem_univ _) hrestrict_inj
  have hcard_rhs : (Finset.univ : Finset ({i // i ∈ I} → Bool)).card = 2 ^ I.card := by
    simp [Fintype.card_pi]
  rw [hcard_rhs] at hle1
  exact le_trans hle1 (Nat.pow_le_pow_right (by decide) hcard_le)

def rowSpace (n p : ℕ) (M : Fin n → Fin n → Bool) : Submodule (ZMod p) (Fin n → ZMod p) :=
  Submodule.span (ZMod p) (Set.range (fun i => Audit.A2790.signVec (M i)))

lemma finrank_rowSpace_lt_of_det_zero {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (M : Fin n → Fin n → Bool)
    (hdet : (Audit.A2790.bernoulliMat n M).det = 0) :
    Module.finrank (ZMod p) (rowSpace n p M) ≤ n - 1 := by
  have hdetp : (Matrix.of (fun i j : Fin n => Audit.A2790.signVec (p := p) (M i) j)).det = 0 := by
    have hmap : Matrix.of (fun i j : Fin n => Audit.A2790.signVec (p := p) (M i) j) =
        (Int.castRingHom (ZMod p)).mapMatrix (Audit.A2790.bernoulliMat n M) := by
      ext i j
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Audit.A2790.bernoulliMat, Audit.A2790.signVec]
      cases M i j <;> simp
    rw [hmap, ← RingHom.map_det, hdet, map_zero]
  have hnot_li : ¬ LinearIndependent (ZMod p) (fun i : Fin n => Audit.A2790.signVec (p := p) (M i)) := by
    intro hli
    have hu : IsUnit (Matrix.of (fun i j : Fin n => Audit.A2790.signVec (p := p) (M i) j)).det := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      exact Matrix.linearIndependent_row_iff_isUnit.mp hli
    exact hu.ne_zero hdetp
  have hlt : Module.finrank (ZMod p) (rowSpace n p M) < n := by
    by_contra hge
    push Not at hge
    have hle : Module.finrank (ZMod p) (rowSpace n p M) ≤ n := by
      have h1 := Submodule.finrank_le (rowSpace n p M)
      simpa [Module.finrank_pi] using h1
    have heq : Module.finrank (ZMod p) (rowSpace n p M) = n := le_antisymm hle hge
    have htop : rowSpace n p M = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_pi] using heq)
    have hli : LinearIndependent (ZMod p) (fun i : Fin n => Audit.A2790.signVec (p := p) (M i)) :=
      linearIndependent_of_top_le_span_of_card_eq_finrank
        (by rw [← htop]; exact le_rfl)
        (by simp)
    exact hnot_li hli
  omega

lemma rank_step_card_le {n p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (r : ℕ) (hr : r + 2 ≤ n) :
    (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter
        (fun M => Module.finrank (ZMod p) (rowSpace n p M) = r)).card : ℝ) ≤
      (2 * (n : ℝ) * (2 : ℝ) ^ ((r : ℤ) - (n : ℤ))) *
        (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter
            (fun M => Module.finrank (ZMod p) (rowSpace n p M) = r + 1)).card : ℝ) := by
  classical
  let Er := (Finset.univ : Finset (Fin n → Fin n → Bool)).filter
    (fun M => Module.finrank (ZMod p) (rowSpace n p M) = r)
  let Er1 := (Finset.univ : Finset (Fin n → Fin n → Bool)).filter
    (fun M => Module.finrank (ZMod p) (rowSpace n p M) = r + 1)
  let restSpace : Fin n → (Fin n → Fin n → Bool) → Submodule (ZMod p) (Fin n → ZMod p) :=
    fun i₀ M => Submodule.span (ZMod p) {v | ∃ j : Fin n, j ≠ i₀ ∧ Audit.A2790.signVec (M j) = v}
  have hcover : Er ⊆ Finset.univ.biUnion fun i₀ : Fin n =>
      (Finset.univ : Finset (Fin n → Fin n → Bool)).filter
        (fun M => Module.finrank (ZMod p) (restSpace i₀ M) = r ∧ Audit.A2790.signVec (M i₀) ∈ restSpace i₀ M) := by
    intro M hM
    have hdim : Module.finrank (ZMod p) (rowSpace n p M) = r := (Finset.mem_filter.mp hM).2
    have hnot_li : ¬ LinearIndependent (ZMod p) (fun i : Fin n => Audit.A2790.signVec (p := p) (M i)) := by
      intro hli
      have hcard : Fintype.card (Fin n) ≤ Module.finrank (ZMod p) (rowSpace n p M) := by
        have hli' : LinearIndependent (ZMod p)
            (fun i : Fin n => (⟨Audit.A2790.signVec (p := p) (M i),
              Submodule.subset_span (Set.mem_range_self i)⟩ : rowSpace n p M)) := by
          rw [Fintype.linearIndependent_iff] at hli ⊢
          intro c hc
          apply hli c
          have := congrArg Subtype.val hc
          simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using this
        exact hli'.fintype_card_le_finrank
      simp only [Fintype.card_fin] at hcard
      omega
    rw [Fintype.linearIndependent_iff] at hnot_li
    push Not at hnot_li
    obtain ⟨c, hc_sum, i₀, hci₀⟩ := hnot_li
    refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hmem_rest : Audit.A2790.signVec (p := p) (M i₀) ∈ restSpace i₀ M := by
      have h1 : c i₀ • Audit.A2790.signVec (p := p) (M i₀) =
          -(∑ j ∈ Finset.univ.erase i₀, c j • Audit.A2790.signVec (p := p) (M j)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hc_sum
        exact eq_neg_of_add_eq_zero_left hc_sum
      have h2 : Audit.A2790.signVec (p := p) (M i₀) =
          (-(c i₀)⁻¹) • ∑ j ∈ Finset.univ.erase i₀, c j • Audit.A2790.signVec (p := p) (M j) := by
        rw [neg_smul, ← smul_neg, ← h1, inv_smul_smul₀ hci₀]
      rw [h2]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨j, (Finset.mem_erase.mp hj).1, rfl⟩
    have heq_sp : restSpace i₀ M = rowSpace n p M := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro v ⟨j, _, rfl⟩
        exact Submodule.subset_span (Set.mem_range_self j)
      · refine Submodule.span_le.mpr ?_
        rintro v ⟨j, rfl⟩
        by_cases hji : j = i₀
        · subst hji; exact hmem_rest
        · exact Submodule.subset_span ⟨j, hji, rfl⟩
    exact ⟨by rw [heq_sp, hdim], hmem_rest⟩
  have hsingle : ∀ i₀ : Fin n,
      (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter
          (fun M => Module.finrank (ZMod p) (restSpace i₀ M) = r ∧
            Audit.A2790.signVec (M i₀) ∈ restSpace i₀ M)).card : ℝ) ≤
        (2 * (2 : ℝ) ^ ((r : ℤ) - (n : ℤ))) * (Er1.card : ℝ) := by
    intro i₀
    let e : (Fin n → Fin n → Bool) ≃ ((Fin n → Bool) × ({j : Fin n // j ≠ i₀} → Fin n → Bool)) :=
      { toFun := fun M => (M i₀, fun j => M j.val)
        invFun := fun p j => if h : j = i₀ then p.1 else p.2 ⟨j, h⟩
        left_inv := fun M => by funext j; by_cases h : j = i₀ <;> simp [h]
        right_inv := fun ⟨b, f⟩ => Prod.ext (by funext i; simp) (by funext j i; simp [j.property]) }
    let S_good := (Finset.univ : Finset ({j : Fin n // j ≠ i₀} → Fin n → Bool)).filter
      (fun f => Module.finrank (ZMod p)
        (Submodule.span (ZMod p) (Set.range (fun j : {j : Fin n // j ≠ i₀} =>
          Audit.A2790.signVec (p := p) (f j)))) = r)
    have hrest_eq : ∀ M : Fin n → Fin n → Bool,
        restSpace i₀ M = Submodule.span (ZMod p)
          (Set.range (fun j : {j : Fin n // j ≠ i₀} => Audit.A2790.signVec (p := p) (M j.val))) := by
      intro M
      dsimp only [restSpace]
      congr 1; ext v
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
      · rintro ⟨⟨j, hj⟩, rfl⟩; exact ⟨j, hj, rfl⟩
    have hcard_in : (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter
        (fun M => Module.finrank (ZMod p) (restSpace i₀ M) = r ∧
          Audit.A2790.signVec (M i₀) ∈ restSpace i₀ M)).card) =
        ∑ f ∈ S_good,
          ((Finset.univ : Finset (Fin n → Bool)).filter
            (fun b => Audit.A2790.signVec (p := p) b ∈
              Submodule.span (ZMod p) (Set.range (fun j : {j : Fin n // j ≠ i₀} =>
                Audit.A2790.signVec (p := p) (f j))))).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun M _ => ⟨fun j => M j.val, M i₀⟩) ?_ ?_ ?_
      · intro M hM
        have ⟨hdim, hmem⟩ := (Finset.mem_filter.mp hM).2
        rw [hrest_eq] at hdim hmem
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdim⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
      · intro M₁ _ M₂ _ heq
        have hf : (fun j : {j : Fin n // j ≠ i₀} => M₁ j.val) = fun j => M₂ j.val :=
          congrArg Sigma.fst heq
        have hb : M₁ i₀ = M₂ i₀ := by
          have := congrArg Sigma.snd heq; simpa using this
        funext j
        by_cases hj : j = i₀
        · subst hj; exact hb
        · exact congrFun hf ⟨j, hj⟩
      · intro ⟨f, b⟩ hfb
        have ⟨hf, hb⟩ := Finset.mem_sigma.mp hfb
        refine ⟨e.symm (b, f), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hrf : restSpace i₀ (e.symm (b, f)) =
              Submodule.span (ZMod p) (Set.range (fun j : {j : Fin n // j ≠ i₀} =>
                Audit.A2790.signVec (p := p) (f j))) := by
            rw [hrest_eq]; congr 1; ext v
            simp only [Set.mem_range, e, Equiv.coe_fn_symm_mk, Subtype.exists]
            constructor <;> rintro ⟨j, hj, rfl⟩ <;> exact ⟨j, hj, by simp [hj]⟩
          rw [hrf]
          have hbi : e.symm (b, f) i₀ = b := by simp [e]
          rw [hbi]
          exact ⟨(Finset.mem_filter.mp hf).2, (Finset.mem_filter.mp hb).2⟩
        · exact Sigma.ext (by funext j i; simp [e, j.property]) (heq_of_eq (by funext i; simp [e]))
    have hcard_out : ∑ f ∈ S_good,
        ((Finset.univ : Finset (Fin n → Bool)).filter
          (fun b => Audit.A2790.signVec (p := p) b ∉
            Submodule.span (ZMod p) (Set.range (fun j : {j : Fin n // j ≠ i₀} =>
              Audit.A2790.signVec (p := p) (f j))))).card ≤ Er1.card := by
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn (fun x => e.symm (x.2, x.1)) ?_ ?_
      · intro ⟨f, b⟩ hfb
        have ⟨hf, hb⟩ := Finset.mem_sigma.mp hfb
        have hdim : Module.finrank (ZMod p) (Submodule.span (ZMod p)
            (Set.range (fun j : {j : Fin n // j ≠ i₀} =>
              Audit.A2790.signVec (p := p) (f j)))) = r := (Finset.mem_filter.mp hf).2
        have hnot : Audit.A2790.signVec (p := p) b ∉ Submodule.span (ZMod p)
            (Set.range (fun j : {j : Fin n // j ≠ i₀} =>
              Audit.A2790.signVec (p := p) (f j))) := (Finset.mem_filter.mp hb).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        set W := Submodule.span (ZMod p) (Set.range (fun j : {j : Fin n // j ≠ i₀} =>
          Audit.A2790.signVec (p := p) (f j)))
        set v := Audit.A2790.signVec (p := p) b
        have hrow_eq : rowSpace n p (e.symm (b, f)) = W ⊔ Submodule.span (ZMod p) {v} := by
          unfold rowSpace
          apply le_antisymm
          · refine Submodule.span_le.mpr ?_
            rintro x ⟨j, rfl⟩
            dsimp only
            by_cases hj : j = i₀
            · subst hj
              have h1 : e.symm (b, f) j = b := by simp [e]
              rw [h1]
              exact Submodule.mem_sup_right (Submodule.subset_span rfl)
            · have h1 : e.symm (b, f) j = f ⟨j, hj⟩ := by simp [e, hj]
              rw [h1]
              exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
          · refine sup_le ?_ ?_
            · refine Submodule.span_le.mpr ?_
              rintro x ⟨⟨j, hj⟩, rfl⟩
              dsimp only
              have h1 : e.symm (b, f) j = f ⟨j, hj⟩ := by simp [e, hj]
              exact Submodule.subset_span ⟨j, by dsimp only; rw [h1]⟩
            · refine Submodule.span_le.mpr ?_
              rintro x rfl
              have h1 : e.symm (b, f) i₀ = b := by simp [e]
              exact Submodule.subset_span ⟨i₀, by dsimp only; rw [h1]⟩
        rw [hrow_eq]
        have hv_ne : v ≠ 0 := fun h0 => hnot (h0 ▸ W.zero_mem)
        have hinf : W ⊓ Submodule.span (ZMod p) {v} = ⊥ := by
          rw [eq_bot_iff]
          intro x ⟨hxW, hxv⟩
          rcases Submodule.mem_span_singleton.mp hxv with ⟨c, rfl⟩
          by_cases hc : c = 0
          · simp [hc]
          · exfalso; apply hnot
            have : v = c⁻¹ • (c • v) := by rw [inv_smul_smul₀ hc]
            rw [this]; exact W.smul_mem _ hxW
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span (ZMod p) {v})
        rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv_ne, hdim] at hadd
        exact hadd
      · intro x _ y _ hxy
        have h1 := e.symm.injective hxy
        cases x; cases y
        simp only [Prod.mk.injEq] at h1
        exact Sigma.ext h1.2 (heq_of_eq h1.1)
    rw [hcard_in, Nat.cast_sum]
    have hterm : ∀ f ∈ S_good,
        (((Finset.univ : Finset (Fin n → Bool)).filter
            (fun b => Audit.A2790.signVec (p := p) b ∈
              Submodule.span (ZMod p) (Set.range (fun j : {j : Fin n // j ≠ i₀} =>
                Audit.A2790.signVec (p := p) (f j))))).card : ℝ) ≤
          (2 * (2 : ℝ) ^ ((r : ℤ) - (n : ℤ))) *
            (((Finset.univ : Finset (Fin n → Bool)).filter
              (fun b => Audit.A2790.signVec (p := p) b ∉
                Submodule.span (ZMod p) (Set.range (fun j : {j : Fin n // j ≠ i₀} =>
                  Audit.A2790.signVec (p := p) (f j))))).card : ℝ) := by
      intro f hf
      set W := Submodule.span (ZMod p) (Set.range (fun j : {j : Fin n // j ≠ i₀} =>
        Audit.A2790.signVec (p := p) (f j)))
      have hdim : Module.finrank (ZMod p) W = r := (Finset.mem_filter.mp hf).2
      have hod : ((Finset.univ : Finset (Fin n → Bool)).filter
          (fun b => Audit.A2790.signVec (p := p) b ∈ W)).card ≤ 2 ^ r := by
        rw [← hdim]; exact odlyzko_zmod hp3 W
      have hsum_card : ((Finset.univ : Finset (Fin n → Bool)).filter
          (fun b => Audit.A2790.signVec (p := p) b ∈ W)).card +
          ((Finset.univ : Finset (Fin n → Bool)).filter
          (fun b => Audit.A2790.signVec (p := p) b ∉ W)).card = 2 ^ n := by
        rw [Finset.card_filter_add_card_filter_not]
        simp [Fintype.card_pi]
      have h2r_le : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ n / 2 := by
        have h1 : 2 ^ (r + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have h1r : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ n := by exact_mod_cast h1
        rw [pow_succ] at h1r; linarith
      have hin_le : (((Finset.univ : Finset (Fin n → Bool)).filter
          (fun b => Audit.A2790.signVec (p := p) b ∈ W)).card : ℝ) ≤ (2 : ℝ) ^ r := by
        exact_mod_cast hod
      have hout_ge : (2 : ℝ) ^ n / 2 ≤ (((Finset.univ : Finset (Fin n → Bool)).filter
          (fun b => Audit.A2790.signVec (p := p) b ∉ W)).card : ℝ) := by
        have hsr : (((Finset.univ : Finset (Fin n → Bool)).filter
            (fun b => Audit.A2790.signVec (p := p) b ∈ W)).card : ℝ) +
            (((Finset.univ : Finset (Fin n → Bool)).filter
            (fun b => Audit.A2790.signVec (p := p) b ∉ W)).card : ℝ) = (2 : ℝ) ^ n := by
          exact_mod_cast hsum_card
        linarith
      have hzpow : (2 : ℝ) ^ ((r : ℤ) - (n : ℤ)) = (2 : ℝ) ^ r / (2 : ℝ) ^ n := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
      rw [hzpow]
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      calc (((Finset.univ : Finset (Fin n → Bool)).filter
              (fun b => Audit.A2790.signVec (p := p) b ∈ W)).card : ℝ)
          ≤ (2 : ℝ) ^ r := hin_le
        _ = 2 * ((2 : ℝ) ^ r / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n / 2) := by field_simp [h2n_pos.ne']
        _ ≤ 2 * ((2 : ℝ) ^ r / (2 : ℝ) ^ n) * _ :=
            mul_le_mul_of_nonneg_left hout_ge (by positivity)
    calc ∑ f ∈ S_good, _
        ≤ ∑ f ∈ S_good, (2 * (2 : ℝ) ^ ((r : ℤ) - (n : ℤ))) * _ :=
          Finset.sum_le_sum hterm
      _ = (2 * (2 : ℝ) ^ ((r : ℤ) - (n : ℤ))) * ∑ f ∈ S_good, _ := by rw [Finset.mul_sum]
      _ ≤ (2 * (2 : ℝ) ^ ((r : ℤ) - (n : ℤ))) * (Er1.card : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_out) (by positivity)
  have hbi : (Er.card : ℝ) ≤ ∑ i₀ : Fin n,
      (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter
        (fun M => Module.finrank (ZMod p) (restSpace i₀ M) = r ∧
          Audit.A2790.signVec (M i₀) ∈ restSpace i₀ M)).card : ℝ) := by
    have h1 := le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    exact_mod_cast h1
  calc (Er.card : ℝ)
      ≤ ∑ i₀ : Fin n, (2 * (2 : ℝ) ^ ((r : ℤ) - (n : ℤ))) * (Er1.card : ℝ) :=
        le_trans hbi (Finset.sum_le_sum fun i₀ _ => hsingle i₀)
    _ = (2 * (n : ℝ) * (2 : ℝ) ^ ((r : ℤ) - (n : ℤ))) * (Er1.card : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ]; ring

lemma finset_prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hx0 := hf x (Finset.mem_insert_self x s)
    have hxs := hfg x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hss := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hxs hss hs0 (le_trans hx0 hxs)

lemma finset_prod_le_prod_subset_one_le {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (hst : s ⊆ t) (f : ι → ℝ) (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.union_sdiff_of_subset hst, Finset.prod_union Finset.disjoint_sdiff]
  have hs0 : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi => le_trans zero_le_one (hf i (hst hi))
  have hd1 : ∀ u : Finset ι, (∀ i ∈ u, 1 ≤ f i) → 1 ≤ ∏ i ∈ u, f i := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simp
    | @insert x u hx ih =>
      intro hu
      rw [Finset.prod_insert hx]
      exact one_le_mul_of_one_le_of_one_le (hu x (Finset.mem_insert_self x u))
        (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))
  exact le_mul_of_one_le_right hs0 (hd1 (t \ s) fun i hi => hf i (Finset.mem_sdiff.mp hi).1)

lemma singularityProb_le_hyperplanes {n p : ℕ} [Fact p.Prime] (hn : 2 ≤ n) (hp3 : 3 ≤ p) :
    Audit.A2790.singularityProb n ≤
      (1 + (n : ℝ) * (2 * (n : ℝ)) ^ (Nat.log 2 (2 * n) + 1)) *
        ∑ k ∈ Finset.Icc n (n * n), ∑ V ∈ Audit.A2790.combGrassmannian n p k,
          Audit.A2790.probAV n p V := by
  classical
  let Er : ℕ → Finset (Fin n → Fin n → Bool) := fun r =>
    (Finset.univ : Finset (Fin n → Fin n → Bool)).filter
      (fun M => Module.finrank (ZMod p) (rowSpace n p M) = r)
  let B : ℝ := (2 * (n : ℝ)) ^ (Nat.log 2 (2 * n) + 1)
  have hEr_le : ∀ s : ℕ, s ≤ n - 1 →
      ((Er (n - 1 - s)).card : ℝ) ≤
        (∏ t ∈ Finset.range s, max 1 (2 * (n : ℝ) * (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ)))) *
          ((Er (n - 1)).card : ℝ) := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have hstep := rank_step_card_le (n := n) (p := p) hp3 (n - 1 - (s + 1)) (by omega)
      have hadd1 : n - 1 - (s + 1) + 1 = n - 1 - s := by omega
      rw [hadd1] at hstep
      have hih := ih (by omega)
      have hexp : ((n - 1 - (s + 1) : ℕ) : ℤ) - (n : ℤ) = -((s + 2 : ℕ) : ℤ) := by omega
      rw [hexp] at hstep
      rw [Finset.prod_range_succ]
      have hle_max : 2 * (n : ℝ) * (2 : ℝ) ^ (-((s + 2 : ℕ) : ℤ)) ≤
          max 1 (2 * (n : ℝ) * (2 : ℝ) ^ (-((s + 2 : ℕ) : ℤ))) := le_max_right _ _
      calc ((Er (n - 1 - (s + 1))).card : ℝ)
          ≤ (2 * (n : ℝ) * (2 : ℝ) ^ (-((s + 2 : ℕ) : ℤ))) * ((Er (n - 1 - s)).card : ℝ) := hstep
        _ ≤ max 1 (2 * (n : ℝ) * (2 : ℝ) ^ (-((s + 2 : ℕ) : ℤ))) * ((Er (n - 1 - s)).card : ℝ) :=
            mul_le_mul_of_nonneg_right hle_max (Nat.cast_nonneg _)
        _ ≤ max 1 (2 * (n : ℝ) * (2 : ℝ) ^ (-((s + 2 : ℕ) : ℤ))) *
              ((∏ t ∈ Finset.range s, max 1 (2 * (n : ℝ) * (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ)))) *
                ((Er (n - 1)).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hih (le_trans zero_le_one (le_max_left _ _))
        _ = _ := by ring
  have hprod_le_B : ∀ s : ℕ,
      (∏ t ∈ Finset.range s, max 1 (2 * (n : ℝ) * (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ)))) ≤ B := by
    intro s
    set L := Nat.log 2 (2 * n) + 1
    have hsplit : ∏ t ∈ Finset.range s, max 1 (2 * (n : ℝ) * (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ))) ≤
        ∏ t ∈ Finset.range L, (2 * (n : ℝ)) := by
      have h1 : ∏ t ∈ Finset.range s, max 1 (2 * (n : ℝ) * (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ))) ≤
          ∏ t ∈ Finset.range (max s L), max 1 (2 * (n : ℝ) * (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ))) :=
        finset_prod_le_prod_subset_one_le (Finset.range_mono (le_max_left _ _)) _
          fun _ _ => le_max_left _ _
      have h2 : ∏ t ∈ Finset.range (max s L), max 1 (2 * (n : ℝ) * (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ))) =
          ∏ t ∈ Finset.range L, max 1 (2 * (n : ℝ) * (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ))) := by
        symm
        refine Finset.prod_subset (Finset.range_mono (le_max_right _ _)) fun t _ ht => ?_
        have hgeL : L ≤ t := by simp only [Finset.mem_range, not_lt] at ht; exact ht
        have h2L : 2 * n < 2 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * n)
        have h2t : (2 * (n : ℝ)) ≤ (2 : ℝ) ^ (t + 2) := by
          have : 2 * n ≤ 2 ^ (t + 2) :=
            le_trans h2L.le (Nat.pow_le_pow_right (by decide) (by omega))
          exact_mod_cast this
        have hle1 : 2 * (n : ℝ) * (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ)) ≤ 1 := by
          rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
          exact (div_le_one (by positivity)).mpr h2t
        exact max_eq_left hle1
      have h3 : ∏ t ∈ Finset.range L, max 1 (2 * (n : ℝ) * (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ))) ≤
          ∏ _t ∈ Finset.range L, (2 * (n : ℝ)) := by
        refine finset_prod_le_prod_real (Finset.range L) _ _
          (fun _ _ => le_trans zero_le_one (le_max_left _ _)) fun t _ => ?_
        have h2n_ge1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hpow_le1 : (2 : ℝ) ^ (-((t + 2 : ℕ) : ℤ)) ≤ 1 := by
          rw [zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        exact max_le h2n_ge1 (mul_le_of_le_one_right (by positivity) hpow_le1)
      linarith
    simpa [B, L, Finset.prod_const] using hsplit
  have hsing_sub : (Finset.univ.filter (fun M : Matrix (Fin n) (Fin n) Bool =>
      (Audit.A2790.bernoulliMat n M).det = 0)) ⊆
      (Finset.range n).biUnion Er := by
    intro M hM
    have hdet : (Audit.A2790.bernoulliMat n M).det = 0 := (Finset.mem_filter.mp hM).2
    have hle := finrank_rowSpace_lt_of_det_zero (p := p) (by omega) M hdet
    exact Finset.mem_biUnion.mpr ⟨Module.finrank (ZMod p) (rowSpace n p M),
      Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcard_sing : ((Finset.univ.filter (fun M : Matrix (Fin n) (Fin n) Bool =>
      (Audit.A2790.bernoulliMat n M).det = 0)).card : ℝ) ≤
      (1 + (n : ℝ) * B) * ((Er (n - 1)).card : ℝ) := by
    have h1 : ((Finset.univ.filter (fun M : Matrix (Fin n) (Fin n) Bool =>
        (Audit.A2790.bernoulliMat n M).det = 0)).card : ℝ) ≤
        ∑ r ∈ Finset.range n, ((Er r).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsing_sub) Finset.card_biUnion_le
    have hsplit_sum : ∑ r ∈ Finset.range n, ((Er r).card : ℝ) =
        ((Er (n - 1)).card : ℝ) + ∑ r ∈ Finset.range (n - 1), ((Er r).card : ℝ) := by
      have hsr := Finset.sum_range_succ (fun r => ((Er r).card : ℝ)) (n - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hsr
      linarith
    have hrest_le : ∑ r ∈ Finset.range (n - 1), ((Er r).card : ℝ) ≤
        (n : ℝ) * B * ((Er (n - 1)).card : ℝ) := by
      have hterm : ∀ r ∈ Finset.range (n - 1), ((Er r).card : ℝ) ≤ B * ((Er (n - 1)).card : ℝ) := by
        intro r hr
        have hrlt := Finset.mem_range.mp hr
        have hEq : r = n - 1 - (n - 1 - r) := by omega
        rw [hEq]
        exact le_trans (hEr_le (n - 1 - r) (by omega))
          (mul_le_mul_of_nonneg_right (hprod_le_B _) (Nat.cast_nonneg _))
      calc ∑ r ∈ Finset.range (n - 1), ((Er r).card : ℝ)
          ≤ ∑ _r ∈ Finset.range (n - 1), (B * ((Er (n - 1)).card : ℝ)) := Finset.sum_le_sum hterm
        _ = ((n - 1 : ℕ) : ℝ) * (B * ((Er (n - 1)).card : ℝ)) := by simp
        _ ≤ (n : ℝ) * (B * ((Er (n - 1)).card : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (Nat.cast_nonneg _))
            exact_mod_cast Nat.sub_le n 1
        _ = (n : ℝ) * B * ((Er (n - 1)).card : ℝ) := by ring
    linarith
  -- Now relate Er (n - 1) to sum of probAV over combGrassmannian
  have hEr_top : ((Er (n - 1)).card : ℝ) / (2 : ℝ) ^ (n * n) ≤
      ∑ k ∈ Finset.Icc n (n * n), ∑ V ∈ Audit.A2790.combGrassmannian n p k,
        Audit.A2790.probAV n p V := by
    have hmem_comb : ∀ M ∈ Er (n - 1),
        ∃ k ∈ Finset.Icc n (n * n), rowSpace n p M ∈ Audit.A2790.combGrassmannian n p k := by
      intro M hM
      set V := rowSpace n p M
      have hdim : Module.finrank (ZMod p) V = n - 1 := (Finset.mem_filter.mp hM).2
      have hnt : Audit.A2790.isNonTrivialHyperplane n p V := by
        refine ⟨hdim, le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1) ?_⟩
        refine Submodule.span_le.mpr ?_
        rintro x ⟨i, rfl⟩
        refine Submodule.subset_span ⟨Submodule.subset_span (Set.mem_range_self i), ?_⟩
        simp only [Audit.A2790.pmCube, Finset.mem_filter, Finset.mem_univ, true_and,
          Audit.A2790.signVec]
        intro j; cases M i j <;> simp
      set c := ((Audit.A2790.pmCube n p).filter (· ∈ V)).card
      have hc_ge2 : 2 ≤ c := by
        have h0in : Audit.A2790.signVec (p := p) (M ⟨0, by omega⟩) ∈
            (Audit.A2790.pmCube n p).filter (· ∈ V) := by
          refine Finset.mem_filter.mpr ⟨?_, Submodule.subset_span (Set.mem_range_self _)⟩
          simp only [Audit.A2790.pmCube, Finset.mem_filter, Finset.mem_univ, true_and,
            Audit.A2790.signVec]
          intro j; cases M ⟨0, by omega⟩ j <;> simp
        have hneg_in : -Audit.A2790.signVec (p := p) (M ⟨0, by omega⟩) ∈
            (Audit.A2790.pmCube n p).filter (· ∈ V) := by
          refine Finset.mem_filter.mpr ⟨?_, V.neg_mem (Submodule.subset_span (Set.mem_range_self _))⟩
          simp only [Audit.A2790.pmCube, Finset.mem_filter, Finset.mem_univ, true_and,
            Pi.neg_apply, Audit.A2790.signVec]
          intro j; cases M ⟨0, by omega⟩ j <;> simp
        have hne : Audit.A2790.signVec (p := p) (M ⟨0, by omega⟩) ≠
            -Audit.A2790.signVec (p := p) (M ⟨0, by omega⟩) := by
          intro heq
          have h1 := congrFun heq ⟨0, by omega⟩
          simp only [Pi.neg_apply, Audit.A2790.signVec] at h1
          have h1ne := zmod_one_ne_neg_one hp3
          cases h0 : M ⟨0, by omega⟩ ⟨0, by omega⟩ <;> simp [h0] at h1
          · exact h1ne h1.symm
          · exact h1ne h1
        have hsub : ({Audit.A2790.signVec (p := p) (M ⟨0, by omega⟩),
            -Audit.A2790.signVec (p := p) (M ⟨0, by omega⟩)} : Finset _) ⊆
            (Audit.A2790.pmCube n p).filter (· ∈ V) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard2 := Finset.card_le_card hsub
        rwa [Finset.card_pair hne] at hcard2
      have hc_le : c ≤ 2 ^ n := by
        have hsub : (Audit.A2790.pmCube n p).filter (· ∈ V) ⊆
            Finset.univ.image (Audit.A2790.signVec (n := n) (p := p)) := by
          intro x hx
          have hpm := (Finset.mem_filter.mp hx).1
          simp only [Audit.A2790.pmCube, Finset.mem_filter, Finset.mem_univ, true_and] at hpm
          refine Finset.mem_image.mpr ⟨fun i => decide (x i = 1), Finset.mem_univ _, ?_⟩
          funext i
          rcases hpm i with h1 | hm1
          · simp [Audit.A2790.signVec, h1]
          · have hne1 : x i ≠ 1 := by
              rw [hm1]; exact (zmod_one_ne_neg_one hp3).symm
            dsimp only [Audit.A2790.signVec]
            simp only [decide_eq_false hne1, Bool.false_eq_true, ↓reduceIte]
            exact hm1.symm
        have h1 := le_trans (Finset.card_le_card hsub) Finset.card_image_le
        simpa [Fintype.card_pi] using h1
      set k := Nat.ceil ((n : ℝ) * (Real.log (c : ℝ) / Real.log 2))
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      have hlogc_ge : 1 ≤ Real.log (c : ℝ) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos, one_mul]
        exact Real.log_le_log (by norm_num) (by exact_mod_cast hc_ge2)
      have hlogc_le : Real.log (c : ℝ) / Real.log 2 ≤ (n : ℝ) := by
        rw [div_le_iff₀ hlog2_pos]
        have h1 : Real.log (c : ℝ) ≤ Real.log ((2 : ℝ) ^ n) :=
          Real.log_le_log hc_pos (by exact_mod_cast hc_le)
        rwa [Real.log_pow] at h1
      have hk_ge : n ≤ k := by
        dsimp only [k]
        have : (n : ℝ) ≤ (n : ℝ) * (Real.log (c : ℝ) / Real.log 2) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact_mod_cast le_trans this (Nat.le_ceil _)
      have hk_le : k ≤ n * n := by
        dsimp only [k]
        rw [Nat.ceil_le]
        have : (n : ℝ) * (Real.log (c : ℝ) / Real.log 2) ≤ (n : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlogc_le (Nat.cast_nonneg _)
        push_cast; exact this
      refine ⟨k, Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩, ?_⟩
      rw [mem_combGrassmannian_iff]
      refine ⟨hnt, ?_, ?_⟩
      · have hk_lt : (k : ℝ) - 1 < (n : ℝ) * (Real.log (c : ℝ) / Real.log 2) := by
          have := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) (le_trans zero_le_one hlogc_ge))
          dsimp only [k]; linarith
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hdiv_lt : (k : ℝ) / (n : ℝ) - 1 / (n : ℝ) < Real.log (c : ℝ) / Real.log 2 := by
          rw [← sub_div, div_lt_iff₀ hn_pos]; linarith
        calc (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - 1 / (n : ℝ))
            < (2 : ℝ) ^ (Real.log (c : ℝ) / Real.log 2) :=
              Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hdiv_lt
          _ = (c : ℝ) := by
              rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2),
                div_mul_cancel₀ _ hlog2_pos.ne', Real.exp_log hc_pos]
      · have hk_ge_r : (n : ℝ) * (Real.log (c : ℝ) / Real.log 2) ≤ (k : ℝ) := Nat.le_ceil _
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hdiv_le : Real.log (c : ℝ) / Real.log 2 ≤ (k : ℝ) / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos]; linarith
        calc (c : ℝ)
            = (2 : ℝ) ^ (Real.log (c : ℝ) / Real.log 2) := by
              rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2),
                div_mul_cancel₀ _ hlog2_pos.ne', Real.exp_log hc_pos]
          _ ≤ (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv_le
    have hsub : Er (n - 1) ⊆ (Finset.Icc n (n * n)).biUnion fun k =>
        (Audit.A2790.combGrassmannian n p k).biUnion fun V =>
          (Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V) := by
      intro M hM
      obtain ⟨k, hk, hVk⟩ := hmem_comb M hM
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_biUnion.mpr ⟨rowSpace n p M, hVk,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    have hcard_le : (Er (n - 1)).card ≤ ∑ k ∈ Finset.Icc n (n * n),
        ∑ V ∈ Audit.A2790.combGrassmannian n p k,
          ((Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)).card := by
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
      exact Finset.sum_le_sum fun k _ => Finset.card_biUnion_le
    have hcast : ((Er (n - 1)).card : ℝ) ≤ ∑ k ∈ Finset.Icc n (n * n),
        ∑ V ∈ Audit.A2790.combGrassmannian n p k,
          (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)).card : ℝ) := by
      exact_mod_cast hcard_le
    have hdiv := div_le_div_of_nonneg_right hcast (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n * n))
    rw [Finset.sum_div] at hdiv
    refine le_trans hdiv (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun V _ => ?_
    unfold Audit.A2790.probAV rowSpace
    congr 2
  unfold Audit.A2790.singularityProb
  calc ((Finset.univ.filter (fun M : Matrix (Fin n) (Fin n) Bool =>
          (Audit.A2790.bernoulliMat n M).det = 0)).card : ℝ) / (2 : ℝ) ^ (n * n)
      ≤ ((1 + (n : ℝ) * B) * ((Er (n - 1)).card : ℝ)) / (2 : ℝ) ^ (n * n) :=
        div_le_div_of_nonneg_right hcard_sing (by positivity)
    _ = (1 + (n : ℝ) * B) * (((Er (n - 1)).card : ℝ) / (2 : ℝ) ^ (n * n)) := by ring
    _ ≤ (1 + (n : ℝ) * B) * _ := mul_le_mul_of_nonneg_left hEr_top (by positivity)

lemma central_binom_div_two_pow_sq_le (s : ℕ) :
    ((s.choose (s / 2) : ℝ) / (2 : ℝ) ^ s) ^ 2 ≤ 2 / ((s : ℝ) + 1) := by
  have heven : ∀ m : ℕ, (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have hrec : ((2 * (m + 1)).choose (m + 1) : ℝ) * ((m + 1 : ℝ)) =
          2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
        have hnat : (2 * (m + 1)).choose (m + 1) * (m + 1) =
            2 * (2 * m + 1) * (2 * m).choose m := by
          have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
          have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
          have hsub1 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
          have hsub2 : 2 * m - m = m := by omega
          rw [hsub1] at h1; rw [hsub2] at h2
          have hfac : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
            have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
            rw [this, Nat.factorial_succ, Nat.factorial_succ]; ring
          have hmf : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
          have hmul : (2 * (m + 1)).choose (m + 1) * (m + 1) * (m.factorial * (m + 1).factorial) =
              2 * (2 * m + 1) * (2 * m).choose m * (m.factorial * (m + 1).factorial) := by
            calc (2 * (m + 1)).choose (m + 1) * (m + 1) * (m.factorial * (m + 1).factorial)
                = (2 * (m + 1)).choose (m + 1) * (m + 1).factorial * (m + 1).factorial := by
                  rw [hmf]; ring
              _ = (2 * (m + 1)).factorial := h1
              _ = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := hfac
              _ = (2 * m + 2) * (2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by
                  rw [← h2]
              _ = 2 * (2 * m + 1) * (2 * m).choose m * (m.factorial * (m + 1).factorial) := by
                  rw [hmf]; ring
          exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (m + 1))) hmul
        exact_mod_cast hnat
      have hrat : ((2 * (m + 1)).choose (m + 1) : ℝ) / (2 : ℝ) ^ (2 * (m + 1)) =
          ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have h2m : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
        have h2m2 : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
          rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]; ring
        rw [h2m2]
        field_simp [hm1, h2m]
        nlinarith [hrec]
      rw [hrat, mul_pow]
      have hstep : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (1 / ((m : ℝ) + 1)) ≤
          1 / (((m + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        have h1 : (0 : ℝ) < (2 * (m : ℝ) + 2) ^ 2 * ((m : ℝ) + 1) := by positivity
        have h2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
        rw [div_pow, mul_one_div, ← div_mul_eq_div_div, div_le_div_iff₀ h1 h2]
        nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) hstep
  rcases Nat.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by ring, Nat.mul_div_right m (by decide : 0 < 2)]
    refine le_trans (heven m) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; linarith
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hch : ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1) ≤
        ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) := by
      have hnat : (2 * m + 1).choose m * (m + 1) = (2 * m + 1) * (2 * m).choose m := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        have hsub1 : 2 * m + 1 - m = m + 1 := by omega
        have hsub2 : 2 * m - m = m := by omega
        rw [hsub1] at h1; rw [hsub2] at h2
        have hmul : (2 * m + 1).choose m * (m + 1) * (m.factorial * m.factorial) =
            (2 * m + 1) * (2 * m).choose m * (m.factorial * m.factorial) := by
          calc (2 * m + 1).choose m * (m + 1) * (m.factorial * m.factorial)
              = (2 * m + 1).choose m * m.factorial * (m + 1).factorial := by
                rw [Nat.factorial_succ]; ring
            _ = (2 * m + 1).factorial := h1
            _ = (2 * m + 1) * (2 * m).factorial := Nat.factorial_succ (2 * m)
            _ = (2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by rw [← h2]
            _ = _ := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos m)) hmul
      have hr : ((2 * m + 1).choose m : ℝ) * ((m : ℝ) + 1) =
          (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by exact_mod_cast hnat
      rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hch_nn : (0 : ℝ) ≤ ((2 * m).choose m : ℝ) := Nat.cast_nonneg _
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
      have h1 : ((2 * m + 1).choose m : ℝ) ≤ 2 * ((2 * m).choose m : ℝ) := by nlinarith
      nlinarith
    have hsq : (((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1)) ^ 2 ≤
        (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hch 2
    refine le_trans hsq (le_trans (heven m) ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; linarith

lemma erdos_littlewood_offord_int {n : ℕ} (a : Fin n → ℤ) :
    let s := (Finset.univ.filter (fun j : Fin n => a j ≠ 0)).card
    (((Finset.univ : Finset (Fin n → Bool)).filter
        (fun b => ∑ j : Fin n, (if b j then (1 : ℤ) else -1) * a j = 0)).card : ℝ) / (2 : ℝ) ^ n ≤
      2 / Real.sqrt ((s : ℝ) + 1) := by
  classical
  set S := Finset.univ.filter (fun j : Fin n => a j ≠ 0)
  set s := S.card
  let e : (Fin n → Bool) ≃ (({j : Fin n // j ∈ S} → Bool) × ({j : Fin n // j ∉ S} → Bool)) :=
    { toFun := fun b => (fun j => b j.val, fun j => b j.val)
      invFun := fun p j => if h : j ∈ S then p.1 ⟨j, h⟩ else p.2 ⟨j, h⟩
      left_inv := fun b => by funext j; by_cases h : j ∈ S <;> simp [h]
      right_inv := fun ⟨f, g⟩ => Prod.ext (by funext j; simp [j.property]) (by funext j; simp [j.property]) }
  have hsum_eq : ∀ b : Fin n → Bool,
      ∑ j : Fin n, (if b j then (1 : ℤ) else -1) * a j =
        ∑ j : {j : Fin n // j ∈ S}, (if b j.val then (1 : ℤ) else -1) * a j.val := by
    intro b
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.sum_coe_sort S (fun j => (if b j then (1 : ℤ) else -1) * a j)]
    · intro j _ hj
      have ha0 : a j = 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; exact hj
      rw [ha0, mul_zero]
  let A_bool := (Finset.univ : Finset ({j : Fin n // j ∈ S} → Bool)).filter
    (fun f => ∑ j : {j : Fin n // j ∈ S}, (if f j then (1 : ℤ) else -1) * a j.val = 0)
  have hcard_eq : ((Finset.univ : Finset (Fin n → Bool)).filter
      (fun b => ∑ j : Fin n, (if b j then (1 : ℤ) else -1) * a j = 0)).card =
      A_bool.card * 2 ^ (n - s) := by
    have hprod : A_bool.card * (Finset.univ : Finset ({j : Fin n // j ∉ S} → Bool)).card =
        (A_bool ×ˢ (Finset.univ : Finset ({j : Fin n // j ∉ S} → Bool))).card :=
      (Finset.card_product _ _).symm
    have hcompl : (Finset.univ : Finset ({j : Fin n // j ∉ S} → Bool)).card = 2 ^ (n - s) := by
      simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const]
      have hsc : Fintype.card {j : Fin n // j ∉ S} = n - s := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
      rw [hsc]
    rw [← hcompl, hprod]
    refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
    · intro b hb
      have h0 := (Finset.mem_filter.mp hb).2
      rw [hsum_eq] at h0
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, Finset.mem_univ _⟩
    · intro b₁ _ b₂ _ heq; exact e.injective heq
    · intro ⟨f, g⟩ hfg
      have hf := (Finset.mem_product.mp hfg).1
      refine ⟨e.symm (f, g), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply _⟩
      rw [hsum_eq]
      have hfeq : ∀ j : {j : Fin n // j ∈ S}, e.symm (f, g) j.val = f j := fun j => by
        simp [e, j.property]
      simp_rw [hfeq]
      exact (Finset.mem_filter.mp hf).2
  -- Map A_bool injectively to an antichain in Finset {j // j ∈ S}
  let toSet : ({j : Fin n // j ∈ S} → Bool) → Finset {j : Fin n // j ∈ S} := fun f =>
    Finset.univ.filter fun j => (if f j then (1 : ℤ) else -1) * a j.val > 0
  have htoSet_inj : Set.InjOn toSet (A_bool : Set ({j : Fin n // j ∈ S} → Bool)) := by
    intro f₁ _ f₂ _ heq
    funext j
    have haj : a j.val ≠ 0 := (Finset.mem_filter.mp j.property).2
    have hmem : j ∈ toSet f₁ ↔ j ∈ toSet f₂ := by rw [heq]
    simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases h1 : f₁ j <;> cases h2 : f₂ j <;> simp [h1, h2] at hmem ⊢ <;> omega
  have hanti : IsAntichain (· ⊆ ·) ((A_bool.image toSet) : Set (Finset {j : Fin n // j ∈ S})) := by
    intro I hI J hJ hIJ hsub
    rcases Finset.mem_image.mp hI with ⟨f₁, hf₁, rfl⟩
    rcases Finset.mem_image.mp hJ with ⟨f₂, hf₂, rfl⟩
    have hsum1 : ∑ j : {j : Fin n // j ∈ S}, (if f₁ j then (1 : ℤ) else -1) * a j.val = 0 :=
      (Finset.mem_filter.mp hf₁).2
    have hsum2 : ∑ j : {j : Fin n // j ∈ S}, (if f₂ j then (1 : ℤ) else -1) * a j.val = 0 :=
      (Finset.mem_filter.mp hf₂).2
    have hterm_val : ∀ (f : {j : Fin n // j ∈ S} → Bool) (j : {j : Fin n // j ∈ S}),
        (if f j then (1 : ℤ) else -1) * a j.val = if j ∈ toSet f then |a j.val| else -|a j.val| := by
      intro f j
      have haj : a j.val ≠ 0 := (Finset.mem_filter.mp j.property).2
      simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_or_gt_of_ne haj with hneg | hpos
      · cases hfj : f j
        · simp [hfj, abs_of_neg hneg, show -a j.val > 0 by omega]; omega
        · simp [hfj, abs_of_neg hneg, show ¬ (a j.val > 0) by omega]
      · cases hfj : f j
        · simp [hfj, abs_of_pos hpos, show ¬ (-a j.val > 0) by omega]; omega
        · simp [hfj, abs_of_pos hpos, hpos]
    have hlt_strict : toSet f₁ ⊂ toSet f₂ := ssubset_iff_subset_ne.mpr ⟨hsub, hIJ⟩
    obtain ⟨j₀, hj₀2, hj₀1⟩ := Finset.exists_of_ssubset hlt_strict
    have hgt : ∑ j : {j : Fin n // j ∈ S}, (if f₁ j then (1 : ℤ) else -1) * a j.val <
        ∑ j : {j : Fin n // j ∈ S}, (if f₂ j then (1 : ℤ) else -1) * a j.val := by
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ _, ?_⟩
      · rw [hterm_val f₁ j, hterm_val f₂ j]
        by_cases h1 : j ∈ toSet f₁
        · rw [if_pos h1, if_pos (hsub h1)]
        · by_cases h2 : j ∈ toSet f₂
          · rw [if_neg h1, if_pos h2]; linarith [abs_nonneg (a j.val)]
          · rw [if_neg h1, if_neg h2]
      · rw [hterm_val f₁ j₀, hterm_val f₂ j₀, if_neg hj₀1, if_pos hj₀2]
        have haj₀ : 0 < |a j₀.val| := abs_pos.mpr (Finset.mem_filter.mp j₀.property).2
        linarith
    linarith
  have hsperner := hanti.sperner
  rw [Finset.card_image_of_injOn htoSet_inj, Fintype.card_coe] at hsperner
  have hle_choose : (((Finset.univ : Finset (Fin n → Bool)).filter
      (fun b => ∑ j : Fin n, (if b j then (1 : ℤ) else -1) * a j = 0)).card : ℝ) / (2 : ℝ) ^ n ≤
      (s.choose (s / 2) : ℝ) / (2 : ℝ) ^ s := by
    rw [hcard_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hs_le_n : s ≤ n := le_trans (Finset.card_le_univ S) (by simp)
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ s * (2 : ℝ) ^ (n - s) := by
      rw [← pow_add, Nat.add_sub_of_le hs_le_n]
    rw [hpow, mul_div_mul_right _ _ (by positivity)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsperner) (by positivity)
  have hsq_le := central_binom_div_two_pow_sq_le s
  have hrt : (s.choose (s / 2) : ℝ) / (2 : ℝ) ^ s ≤ 2 / Real.sqrt ((s : ℝ) + 1) := by
    have h1 : ((s.choose (s / 2) : ℝ) / (2 : ℝ) ^ s) ^ 2 ≤ (2 / Real.sqrt ((s : ℝ) + 1)) ^ 2 := by
      have hsq2 : (2 / Real.sqrt ((s : ℝ) + 1)) ^ 2 = (2 : ℝ) ^ 2 / ((s : ℝ) + 1) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
      rw [hsq2]
      exact le_trans hsq_le (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    exact le_of_sq_le_sq h1 (by positivity)
  exact le_trans hle_choose hrt

lemma hyperplane_integer_normal {n p : ℕ} [Fact p.Prime] (hn : 2 ≤ n)
    (hp_big : 2 * n.factorial < p)
    (V : Submodule (ZMod p) (Fin n → ZMod p))
    (hnt : Audit.A2790.isNonTrivialHyperplane n p V) :
    ∃ a : Fin n → ℤ,
      (∃ j : Fin n, (a j : ZMod p) ≠ 0) ∧
      (∀ x : Fin n → ZMod p, x ∈ V ↔ ∑ j : Fin n, x j * (a j : ZMod p) = 0) ∧
      (∀ b : Fin n → Bool, Audit.A2790.signVec (p := p) b ∈ V ↔
        ∑ j : Fin n, (if b j then (1 : ℤ) else -1) * a j = 0) := by
  classical
  have hp3 : 3 ≤ p := by
    have : 2 ≤ n.factorial := by
      calc 2 = Nat.factorial 2 := by decide
        _ ≤ n.factorial := Nat.factorial_le hn
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set S : Set (Fin (m + 1) → ZMod p) := {x : Fin (m + 1) → ZMod p | x ∈ V ∧ x ∈ Audit.A2790.pmCube (m + 1) p}
  have hspan : Submodule.span (ZMod p) S = V := hnt.2
  have hdim : Module.finrank (ZMod p) V = m := by have := hnt.1; omega
  let S_sub : Set V := {v : V | v.val ∈ Audit.A2790.pmCube (m + 1) p}
  have hspan_sub : Submodule.span (ZMod p) S_sub = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v.val ∈ Submodule.span (ZMod p) S := hspan.symm ▸ v.property
    refine Submodule.span_induction (p := fun x hx => (⟨x, hspan ▸ hx⟩ : V) ∈ Submodule.span (ZMod p) S_sub)
      (fun x hx => Submodule.subset_span hx.2) (Submodule.zero_mem _)
      (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 => Submodule.smul_mem _ c h1) hv
  obtain ⟨B_set, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent (ZMod p) S_sub
  have hB_top : Submodule.span (ZMod p) B_set = ⊤ := le_antisymm le_top (hspan_sub ▸ hB_span.ge)
  let bV : Module.Basis B_set (ZMod p) V := (Module.Basis.span hB_li).map
    (LinearEquiv.ofTop _ (by rw [Subtype.range_coe_subtype]; exact hB_top))
  have hB_fin : Finite B_set := by
    have := Module.Finite.of_basis bV
    exact Finite.of_fintype _
  have hB_card : Nat.card B_set = m := by
    rw [← Module.finrank_eq_nat_card_basis bV, hdim]
  let eB : Fin m ≃ B_set := (Finite.equivFinOfCardEq hB_card).symm
  let v_row : Fin m → Fin (m + 1) → ZMod p := fun i => (eB i).val.val
  have hv_li : LinearIndependent (ZMod p) v_row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : ∑ k : Fin m, c k • (eB k).val = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower, v_row] using hc
    have hli_e : LinearIndependent (ZMod p) (fun k : Fin m => (eB k).val) :=
      hB_li.comp eB eB.injective
    exact (Fintype.linearIndependent_iff.mp hli_e) c h0 i
  have hv_mem : ∀ i, v_row i ∈ V := fun i => (eB i).val.property
  have hv_pm : ∀ i, v_row i ∈ Audit.A2790.pmCube (m + 1) p := fun i => hB_sub (eB i).property
  let z_row : Fin m → Fin (m + 1) → ℤ := fun i j => if v_row i j = 1 then 1 else -1
  have hz_cast : ∀ i j, (z_row i j : ZMod p) = v_row i j := by
    intro i j
    have hpm := (Finset.mem_filter.mp (hv_pm i)).2 j
    dsimp only [z_row]
    rcases hpm with h1 | hm1
    · simp [h1]
    · have hne1 : v_row i j ≠ 1 := by rw [hm1]; exact (zmod_one_ne_neg_one hp3).symm
      rw [if_neg hne1, Int.cast_neg, Int.cast_one, hm1]
  have hz_abs : ∀ i j, |z_row i j| = 1 := by
    intro i j; dsimp only [z_row]; split_ifs <;> norm_num
  have hsp_v : Submodule.span (ZMod p) (Set.range v_row) = V := by
    have hle : Submodule.span (ZMod p) (Set.range v_row) ≤ V :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hv_mem i)
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hv_li, Fintype.card_fin, hdim])
  let a : Fin (m + 1) → ℤ := fun j =>
    (-1 : ℤ) ^ j.val * (Matrix.of fun (i : Fin m) (k : Fin m) => z_row i (j.succAbove k)).det
  have ha_bound : ∀ j : Fin (m + 1), |a j| ≤ (m.factorial : ℤ) := by
    intro j
    dsimp only [a]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Matrix.det_apply]
    calc |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ •
            ∏ i : Fin m, (Matrix.of fun (i' : Fin m) (k : Fin m) => z_row i' (j.succAbove k)) (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ •
            ∏ i : Fin m, (Matrix.of fun (i' : Fin m) (k : Fin m) => z_row i' (j.succAbove k)) (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _σ : Equiv.Perm (Fin m), (1 : ℤ) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Units.smul_def, zsmul_eq_mul, abs_mul]
          have hprod : |∏ i : Fin m, z_row (σ i) (j.succAbove i)| = 1 := by
            rw [Finset.abs_prod]
            simp [hz_abs]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
            simp [h, Matrix.of_apply, hprod]
      _ = (m.factorial : ℤ) := by simp [Fintype.card_perm]
  have ha_orth_z : ∀ r : Fin m, ∑ j : Fin (m + 1), z_row r j * a j = 0 := by
    intro r
    let M_ext : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      Matrix.of fun i j => Fin.cases (z_row r j) (fun i' => z_row i' j) i
    have hdet0 : M_ext.det = 0 := by
      refine Matrix.det_zero_of_row_eq (i := 0) (j := r.succ) (Fin.succ_ne_zero r).symm ?_
      funext j; simp [M_ext]
    rw [Matrix.det_succ_row_zero] at hdet0
    have heq : ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.val * M_ext 0 j * (M_ext.submatrix Fin.succ j.succAbove).det =
        ∑ j : Fin (m + 1), z_row r j * a j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : M_ext.submatrix Fin.succ j.succAbove =
          Matrix.of fun (i : Fin m) (k : Fin m) => z_row i (j.succAbove k) := by
        ext i k; simp [M_ext]
      rw [hsub]
      dsimp only [a, M_ext]
      simp only [Matrix.of_apply, Fin.cases_zero]
      ring
    linarith
  have ha_nz : ∃ j : Fin (m + 1), (a j : ZMod p) ≠ 0 := by
    have hcol_span : Module.finrank (ZMod p)
        (Submodule.span (ZMod p) (Set.range (fun j : Fin (m + 1) => fun i : Fin m => v_row i j))) = m := by
      let A_mat : Matrix (Fin m) (Fin (m + 1)) (ZMod p) := Matrix.of v_row
      have hrank_tr : A_mat.transpose.rank = m := by
        rw [Matrix.rank_eq_finrank_span_cols]
        have hr : A_mat.transpose.col = v_row := by funext i j; rfl
        rw [hr, hsp_v, hdim]
      have hrank : A_mat.rank = m := by
        rw [← Matrix.rank_transpose]; exact hrank_tr
      rw [Matrix.rank_eq_finrank_span_cols] at hrank
      have hcol_eq : A_mat.col = (fun j : Fin (m + 1) => fun i : Fin m => v_row i j) := by
        funext j i; rfl
      rwa [hcol_eq] at hrank
    obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent (ZMod p)
      (Set.range (fun j : Fin (m + 1) => fun i : Fin m => v_row i j))
    letI : Fintype I := Fintype.ofFinite I
    have hI_card : Fintype.card I = m := by
      have h1 := finrank_span_eq_card hI_li
      rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hI_span, hcol_span] at h1
      exact h1.symm
    choose idx hidx using fun x : I => hI_sub x.property
    have hidx_inj : Function.Injective idx := fun x y h => Subtype.ext (by rw [← hidx x, ← hidx y, h])
    let img : Finset (Fin (m + 1)) := Finset.univ.image idx
    have himg_card : img.card = m := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hI_card]
    have hcompl_ne : (Finset.univ \ img).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have h1 : Finset.univ ⊆ img := Finset.sdiff_eq_empty_iff_subset.mp h
      have h2 := Finset.card_le_card h1
      simp only [Finset.card_univ, Fintype.card_fin, himg_card] at h2
      omega
    obtain ⟨j₀, hj₀⟩ := hcompl_ne
    have hj₀_not : j₀ ∉ img := (Finset.mem_sdiff.mp hj₀).2
    have himg_eq : img = Finset.univ.erase j₀ := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        refine Finset.mem_erase.mpr ⟨fun h => hj₀_not (h ▸ hx), Finset.mem_univ _⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin, himg_card]
        omega
    refine ⟨j₀, ?_⟩
    have hdet_cast : ((Matrix.of fun (i : Fin m) (k : Fin m) => z_row i (j₀.succAbove k)).det : ZMod p) =
        (Matrix.of fun (i : Fin m) (k : Fin m) => v_row i (j₀.succAbove k)).det := by
      have hm : (Matrix.of fun (i : Fin m) (k : Fin m) => v_row i (j₀.succAbove k)) =
          (Int.castRingHom (ZMod p)).mapMatrix
            (Matrix.of fun (i : Fin m) (k : Fin m) => z_row i (j₀.succAbove k)) := by
        ext i k; simp [hz_cast]
      rw [hm, ← RingHom.map_det]; rfl
    have hcol_li : LinearIndependent (ZMod p) (fun k : Fin m => fun i : Fin m => v_row i (j₀.succAbove k)) := by
      have hmem : ∀ k : Fin m, j₀.succAbove k ∈ img := fun k => by
        rw [himg_eq]; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j₀ k, Finset.mem_univ _⟩
      have hex : ∀ k : Fin m, ∃ x : I, idx x = j₀.succAbove k := fun k => by
        rcases Finset.mem_image.mp (hmem k) with ⟨x, _, hx⟩
        exact ⟨x, hx⟩
      choose x_of hx_of using hex
      have hx_inj : Function.Injective x_of := fun k₁ k₂ h =>
        Fin.succAbove_right_injective (by rw [← hx_of k₁, ← hx_of k₂, h])
      have hfun : (fun k : Fin m => fun i : Fin m => v_row i (j₀.succAbove k)) =
          (fun x : I => (x : Fin m → ZMod p)) ∘ x_of := by
        funext k; simp only [Function.comp_apply, ← hx_of k, hidx]
      rw [hfun]
      exact hI_li.comp x_of hx_inj
    have hdet_ne : (Matrix.of fun (i : Fin m) (k : Fin m) => v_row i (j₀.succAbove k)).det ≠ 0 := by
      have hu := Matrix.linearIndependent_cols_iff_isUnit.mp hcol_li
      exact (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero
    dsimp only [a]
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hdet_cast]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet_ne
  let kerA : Submodule (ZMod p) (Fin (m + 1) → ZMod p) :=
    { carrier := {x | ∑ j : Fin (m + 1), x j * (a j : ZMod p) = 0}
      add_mem' := fun hx hy => by
        simp only [Set.mem_setOf_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib] at *
        rw [hx, hy, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at *
        rw [hx, mul_zero] }
  have hV_eq : V = kerA := by
    have hV_le : V ≤ kerA := by
      rw [← hsp_v]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨r, rfl⟩
      show ∑ j : Fin (m + 1), v_row r j * (a j : ZMod p) = 0
      have hc := congrArg (Int.castRingHom (ZMod p)) (ha_orth_z r)
      simp only [map_sum, map_mul, map_zero, Int.coe_castRingHom] at hc
      have hcast_eq : ∑ j : Fin (m + 1), (z_row r j : ZMod p) * (a j : ZMod p) =
          ∑ j : Fin (m + 1), v_row r j * (a j : ZMod p) :=
        Finset.sum_congr rfl fun j _ => by rw [hz_cast]
      rw [← hcast_eq]; exact hc
    have hker_ne_top : kerA ≠ ⊤ := by
      obtain ⟨j₀, hj₀⟩ := ha_nz
      intro htop
      have hmem : Pi.single (M := fun _ : Fin (m + 1) => ZMod p) j₀ (1 : ZMod p) ∈ kerA :=
        htop ▸ Submodule.mem_top
      have h0 : ∑ j : Fin (m + 1),
          Pi.single (M := fun _ : Fin (m + 1) => ZMod p) j₀ (1 : ZMod p) j * (a j : ZMod p) = 0 := hmem
      rw [Finset.sum_eq_single j₀] at h0
      · simp at h0; exact hj₀ h0
      · intro j _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    have hker_dim : Module.finrank (ZMod p) kerA ≤ m := by
      have hlt : Module.finrank (ZMod p) kerA < m + 1 := by
        by_contra hge
        push Not at hge
        have hle : Module.finrank (ZMod p) kerA ≤ m + 1 := by
          simpa [Module.finrank_pi] using Submodule.finrank_le kerA
        exact hker_ne_top (Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_pi] using le_antisymm hle hge))
      omega
    exact Submodule.eq_of_le_of_finrank_eq hV_le (le_antisymm (Submodule.finrank_mono hV_le) (by omega))
  refine ⟨a, ha_nz, fun x => by rw [hV_eq]; rfl, ?_⟩
  intro b
  rw [hV_eq]
  change ∑ j : Fin (m + 1), Audit.A2790.signVec (p := p) b j * (a j : ZMod p) = 0 ↔ _
  set S_int : ℤ := ∑ j : Fin (m + 1), (if b j then (1 : ℤ) else -1) * a j
  have hS_cast : (S_int : ZMod p) = ∑ j : Fin (m + 1), Audit.A2790.signVec (p := p) b j * (a j : ZMod p) := by
    dsimp only [S_int]
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul]; congr 1
    unfold Audit.A2790.signVec; cases b j <;> simp
  rw [← hS_cast]
  constructor
  · intro h0
    have hdvd : (p : ℤ) ∣ S_int := (ZMod.intCast_zmod_eq_zero_iff_dvd S_int p).mp h0
    have hS_abs : |S_int| ≤ ((m + 1).factorial : ℤ) := by
      calc |S_int|
          ≤ ∑ j : Fin (m + 1), |(if b j then (1 : ℤ) else -1) * a j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin (m + 1), (m.factorial : ℤ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have h1 : |(if b j then (1 : ℤ) else -1)| = 1 := by cases b j <;> norm_num
            rw [h1, one_mul]; exact ha_bound j
        _ = ((m + 1 : ℕ) : ℤ) * (m.factorial : ℤ) := by simp
        _ = ((m + 1).factorial : ℤ) := by rw [Nat.factorial_succ, Nat.cast_mul]
    have hS_lt : |S_int| < (p : ℤ) := by
      have hp_z : 2 * ((m + 1).factorial : ℤ) < (p : ℤ) := by exact_mod_cast hp_big
      have hf_pos : (0 : ℤ) ≤ ((m + 1).factorial : ℤ) := Nat.cast_nonneg _
      linarith
    by_contra hne
    have hdvd_abs : (p : ℤ) ∣ |S_int| := by
      rcases le_or_gt 0 S_int with hge | hlt
      · rwa [abs_of_nonneg hge]
      · rw [abs_of_neg hlt]; exact dvd_neg.mpr hdvd
    have hge := Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
    linarith
  · intro h0; rw [h0, Int.cast_zero]

lemma binomial_tail_le (n m : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∑ s ∈ Finset.range (m + 1), (n.choose s : ℝ)) ≤ (1 + t) ^ n / t ^ m := by
  have h1 : t ^ m * ∑ s ∈ Finset.range (m + 1), (n.choose s : ℝ) ≤ (1 + t) ^ n := by
    rw [Finset.mul_sum]
    calc ∑ s ∈ Finset.range (m + 1), t ^ m * (n.choose s : ℝ)
        ≤ ∑ s ∈ Finset.range (m + 1), t ^ s * (n.choose s : ℝ) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht0.le ht1 hsm) (Nat.cast_nonneg _)
      _ ≤ ∑ s ∈ Finset.range (n + 1), t ^ s * (n.choose s : ℝ) := by
          by_cases hmn : m ≤ n
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun _ _ _ => by positivity)
          · have hsplit : Finset.range (m + 1) = Finset.range (n + 1) ∪
                (Finset.range (m + 1) \ Finset.range (n + 1)) :=
              (Finset.union_sdiff_of_subset (Finset.range_mono (by omega))).symm
            rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
            have hzero : ∑ s ∈ Finset.range (m + 1) \ Finset.range (n + 1),
                t ^ s * (n.choose s : ℝ) = 0 := by
              refine Finset.sum_eq_zero fun s hs => ?_
              have hgt : n < s := by
                have := (Finset.mem_sdiff.mp hs).2
                simp only [Finset.mem_range, not_lt] at this; omega
              rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
            rw [hzero, add_zero]
      _ = (t + 1) ^ n := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = (1 + t) ^ n := by rw [add_comm]
  exact (le_div_iff₀ (pow_pos ht0 m)).mpr (by linarith)

lemma sparse_kernel_prob_le {n p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (m : ℕ) (hm : m ≤ n) :
    (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M =>
        ∃ a : Fin n → ZMod p, (∃ j, a j ≠ 0) ∧
          (Finset.univ.filter (fun j => a j ≠ 0)).card ≤ m ∧
          ∀ i : Fin n, ∑ j : Fin n, Audit.A2790.signVec (p := p) (M i) j * a j = 0)).card : ℝ) /
      (2 : ℝ) ^ (n * n) ≤
      (n : ℝ) * (2 : ℝ) ^ ((m : ℤ) - (n : ℤ)) * ∑ s ∈ Finset.range (m + 1), (n.choose s : ℝ) := by
  classical
  let E_sparse := (Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M =>
    ∃ a : Fin n → ZMod p, (∃ j, a j ≠ 0) ∧
      (Finset.univ.filter (fun j => a j ≠ 0)).card ≤ m ∧
      ∀ i : Fin n, ∑ j : Fin n, Audit.A2790.signVec (p := p) (M i) j * a j = 0)
  let colVec : (Fin n → Fin n → Bool) → Fin n → Fin n → ZMod p :=
    fun M j i => Audit.A2790.signVec (p := p) (M i) j
  let S_cands := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ m)
  have hcover : E_sparse ⊆ S_cands.biUnion fun S => S.biUnion fun j₀ =>
      (Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M =>
        colVec M j₀ ∈ Submodule.span (ZMod p)
          (Set.range (fun j : {j : Fin n // j ∈ S.erase j₀} => colVec M j.val))) := by
    intro M hM
    obtain ⟨a, ⟨j₀, hj₀⟩, hcard, horth⟩ := (Finset.mem_filter.mp hM).2
    set S := Finset.univ.filter (fun j : Fin n => a j ≠ 0)
    have hj₀_mem : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j₀, hj₀_mem⟩
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_pos, hcard⟩,
      Finset.mem_biUnion.mpr ⟨j₀, hj₀_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
    have hsum0 : ∑ j ∈ S, a j • colVec M j = 0 := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, colVec]
      have hsub := Finset.sum_subset (Finset.subset_univ S) (f := fun j => a j * Audit.A2790.signVec (p := p) (M i) j)
        (fun j _ hj => by
          have : a j = 0 := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; exact hj
          rw [this, zero_mul])
      rw [hsub]
      simpa only [mul_comm] using horth i
    rw [← Finset.add_sum_erase _ _ hj₀_mem] at hsum0
    have hcol : colVec M j₀ = (-(a j₀)⁻¹) • ∑ j ∈ S.erase j₀, a j • colVec M j := by
      have h1 := eq_neg_of_add_eq_zero_left hsum0
      rw [neg_smul, ← smul_neg, ← h1, inv_smul_smul₀ hj₀]
    rw [hcol]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  have hsingle : ∀ S ∈ S_cands, ∀ j₀ ∈ S,
      (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M =>
          colVec M j₀ ∈ Submodule.span (ZMod p)
            (Set.range (fun j : {j : Fin n // j ∈ S.erase j₀} => colVec M j.val)))).card : ℝ) /
        (2 : ℝ) ^ (n * n) ≤ (2 : ℝ) ^ ((m : ℤ) - (n : ℤ)) := by
    intro S hS j₀ hj₀
    have hSm : S.card ≤ m := (Finset.mem_filter.mp hS).2.2
    let e : (Fin n → Fin n → Bool) ≃ ((Fin n → Bool) × ({j : Fin n // j ≠ j₀} → Fin n → Bool)) :=
      { toFun := fun M => (fun i => M i j₀, fun j i => M i j.val)
        invFun := fun p i j => if h : j = j₀ then p.1 i else p.2 ⟨j, h⟩ i
        left_inv := fun M => by funext i j; by_cases h : j = j₀ <;> simp [h]
        right_inv := fun ⟨b, f⟩ => Prod.ext (by funext i; simp) (by funext j i; simp [j.property]) }
    have hcard_eq : ((Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M =>
        colVec M j₀ ∈ Submodule.span (ZMod p)
          (Set.range (fun j : {j : Fin n // j ∈ S.erase j₀} => colVec M j.val)))).card =
        ∑ f : ({j : Fin n // j ≠ j₀} → Fin n → Bool),
          ((Finset.univ : Finset (Fin n → Bool)).filter (fun b =>
            Audit.A2790.signVec (p := p) b ∈ Submodule.span (ZMod p)
              (Set.range (fun j : {j : Fin n // j ∈ S.erase j₀} =>
                Audit.A2790.signVec (p := p) (f ⟨j.val, (Finset.mem_erase.mp j.property).1⟩))))).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun M _ => ⟨fun j i => M i j.val, fun i => M i j₀⟩) ?_ ?_ ?_
      · intro M hM
        have hm := (Finset.mem_filter.mp hM).2
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hcol_b : Audit.A2790.signVec (p := p) (fun i => M i j₀) = colVec M j₀ := rfl
        rw [hcol_b]; exact hm
      · intro M₁ _ M₂ _ heq
        have hf := congrArg Sigma.fst heq
        have hb : (fun i => M₁ i j₀) = fun i => M₂ i j₀ := by
          have := congrArg Sigma.snd heq; simpa using this
        funext i j
        by_cases hj : j = j₀
        · subst hj; exact congrFun hb i
        · exact congrFun (congrFun hf ⟨j, hj⟩) i
      · intro ⟨f, b⟩ hfb
        have hb := (Finset.mem_sigma.mp hfb).2
        refine ⟨e.symm (b, f), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have h1 : colVec (e.symm (b, f)) j₀ = Audit.A2790.signVec (p := p) b := by
            funext i; simp only [colVec, e, Equiv.coe_fn_symm_mk, Audit.A2790.signVec, dite_true]
          have h2 : (fun j : {j : Fin n // j ∈ S.erase j₀} => colVec (e.symm (b, f)) j.val) =
              fun j => Audit.A2790.signVec (p := p) (f ⟨j.val, (Finset.mem_erase.mp j.property).1⟩) := by
            funext j i
            simp only [colVec, e, Equiv.coe_fn_symm_mk, Audit.A2790.signVec,
              dif_neg (Finset.mem_erase.mp j.property).1]
          rw [h1, h2]; exact (Finset.mem_filter.mp hb).2
        · exact Sigma.ext
            (by funext j i; simp only [e, Equiv.coe_fn_symm_mk]; rw [dif_neg j.property])
            (heq_of_eq (by funext i; simp only [e, Equiv.coe_fn_symm_mk, dite_true]))
    rw [hcard_eq, Nat.cast_sum]
    have hterm : ∀ f : ({j : Fin n // j ≠ j₀} → Fin n → Bool),
        (((Finset.univ : Finset (Fin n → Bool)).filter (fun b =>
          Audit.A2790.signVec (p := p) b ∈ Submodule.span (ZMod p)
            (Set.range (fun j : {j : Fin n // j ∈ S.erase j₀} =>
              Audit.A2790.signVec (p := p) (f ⟨j.val, (Finset.mem_erase.mp j.property).1⟩))))).card : ℝ) ≤
          (2 : ℝ) ^ m := by
      intro f
      set W := Submodule.span (ZMod p)
        (Set.range (fun j : {j : Fin n // j ∈ S.erase j₀} =>
          Audit.A2790.signVec (p := p) (f ⟨j.val, (Finset.mem_erase.mp j.property).1⟩)))
      have hod := odlyzko_zmod hp3 W
      have hdim : Module.finrank (ZMod p) W ≤ m := by
        have h1 := finrank_span_le_card (R := ZMod p)
          (Set.range (fun j : {j : Fin n // j ∈ S.erase j₀} =>
            Audit.A2790.signVec (p := p) (f ⟨j.val, (Finset.mem_erase.mp j.property).1⟩)))
        have h2 : (Set.range (fun j : {j : Fin n // j ∈ S.erase j₀} =>
            Audit.A2790.signVec (p := p) (f ⟨j.val, (Finset.mem_erase.mp j.property).1⟩))).toFinset.card ≤
            (S.erase j₀).card := by
          rw [Set.toFinset_range]
          exact le_trans Finset.card_image_le (by simp [Fintype.card_coe])
        have h3 : (S.erase j₀).card ≤ m := le_trans (Finset.card_erase_le) hSm
        exact le_trans h1 (le_trans h2 h3)
      exact_mod_cast le_trans hod (Nat.pow_le_pow_right (by decide) hdim)
    have hsum_le : (∑ f : ({j : Fin n // j ≠ j₀} → Fin n → Bool),
        (((Finset.univ : Finset (Fin n → Bool)).filter (fun b =>
          Audit.A2790.signVec (p := p) b ∈ Submodule.span (ZMod p)
            (Set.range (fun j : {j : Fin n // j ∈ S.erase j₀} =>
              Audit.A2790.signVec (p := p) (f ⟨j.val, (Finset.mem_erase.mp j.property).1⟩))))).card : ℝ)) ≤
        (2 : ℝ) ^ (n * (n - 1)) * (2 : ℝ) ^ m := by
      calc _ ≤ ∑ _f : ({j : Fin n // j ≠ j₀} → Fin n → Bool), (2 : ℝ) ^ m :=
            Finset.sum_le_sum fun f _ => hterm f
        _ = (Fintype.card ({j : Fin n // j ≠ j₀} → Fin n → Bool) : ℝ) * (2 : ℝ) ^ m := by
            simp [Finset.sum_const, Finset.card_univ]
        _ = (2 : ℝ) ^ (n * (n - 1)) * (2 : ℝ) ^ m := by
            congr 1
            have hc : Fintype.card ({j : Fin n // j ≠ j₀} → Fin n → Bool) = 2 ^ (n * (n - 1)) := by
              simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin, ← pow_mul, mul_comm]
              have hne_c : Fintype.card {j : Fin n // j ≠ j₀} = n - 1 := by
                rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
              rw [hne_c]
            exact_mod_cast hc
    have hnn : n * (n - 1) + n = n * n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · calc n * (n - 1) + n = n * (n - 1 + 1) := by ring
          _ = n * n := by rw [Nat.sub_add_cancel hpos]
    calc _ ≤ ((2 : ℝ) ^ (n * (n - 1)) * (2 : ℝ) ^ m) / (2 : ℝ) ^ (n * n) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (2 : ℝ) ^ m / (2 : ℝ) ^ n := by
          rw [← hnn, pow_add]
          field_simp
      _ = (2 : ℝ) ^ ((m : ℤ) - (n : ℤ)) := by
          rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
  have hbi : (E_sparse.card : ℝ) / (2 : ℝ) ^ (n * n) ≤
      ∑ S ∈ S_cands, ∑ j₀ ∈ S,
        (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M =>
          colVec M j₀ ∈ Submodule.span (ZMod p)
            (Set.range (fun j : {j : Fin n // j ∈ S.erase j₀} => colVec M j.val)))).card : ℝ) /
        (2 : ℝ) ^ (n * n) := by
    have h1 : E_sparse.card ≤ ∑ S ∈ S_cands, ∑ j₀ ∈ S,
        ((Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M =>
          colVec M j₀ ∈ Submodule.span (ZMod p)
            (Set.range (fun j : {j : Fin n // j ∈ S.erase j₀} => colVec M j.val)))).card := by
      refine le_trans (Finset.card_le_card hcover) (le_trans Finset.card_biUnion_le ?_)
      exact Finset.sum_le_sum fun S _ => Finset.card_biUnion_le
    have h1r : (E_sparse.card : ℝ) ≤ ∑ S ∈ S_cands, ∑ j₀ ∈ S,
        (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M =>
          colVec M j₀ ∈ Submodule.span (ZMod p)
            (Set.range (fun j : {j : Fin n // j ∈ S.erase j₀} => colVec M j.val)))).card : ℝ) := by
      exact_mod_cast h1
    simpa only [Finset.sum_div] using div_le_div_of_nonneg_right h1r (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n * n))
  have hScard : (S_cands.card : ℝ) ≤ ∑ s ∈ Finset.range (m + 1), (n.choose s : ℝ) := by
    have hsub : S_cands ⊆ (Finset.range (m + 1)).biUnion fun s =>
        Finset.powersetCard s (Finset.univ : Finset (Fin n)) := by
      intro S hS
      have hSm := (Finset.mem_filter.mp hS).2.2
      exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩⟩
    have h1 := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h1
    exact_mod_cast h1
  calc (E_sparse.card : ℝ) / (2 : ℝ) ^ (n * n)
      ≤ ∑ S ∈ S_cands, ∑ _j₀ ∈ S, (2 : ℝ) ^ ((m : ℤ) - (n : ℤ)) :=
        le_trans hbi (Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun j₀ hj₀ => hsingle S hS j₀ hj₀)
    _ ≤ ∑ _S ∈ S_cands, ((n : ℝ) * (2 : ℝ) ^ ((m : ℤ) - (n : ℤ))) := by
        refine Finset.sum_le_sum fun S _ => ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hle : S.card ≤ n := le_trans (Finset.card_le_univ S) (by simp)
        exact_mod_cast hle
    _ = (S_cands.card : ℝ) * ((n : ℝ) * (2 : ℝ) ^ ((m : ℤ) - (n : ℤ))) := by
        simp [Finset.sum_const]
    _ ≤ (∑ s ∈ Finset.range (m + 1), (n.choose s : ℝ)) * ((n : ℝ) * (2 : ℝ) ^ ((m : ℤ) - (n : ℤ))) :=
        mul_le_mul_of_nonneg_right hScard (by positivity)
    _ = (n : ℝ) * (2 : ℝ) ^ ((m : ℤ) - (n : ℤ)) * ∑ s ∈ Finset.range (m + 1), (n.choose s : ℝ) := by ring

lemma regime2_bound {n p : ℕ} [Fact p.Prime] (hn : 4 ≤ n) (hp_big : 2 * n.factorial < p) :
    ∑ k ∈ (Finset.Icc n (n * n)).filter (fun k : ℕ => 100 / Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ))),
      ∑ V ∈ Audit.A2790.combGrassmannian n p k, Audit.A2790.probAV n p V ≤
      (n : ℝ) * (2 : ℝ) ^ (((n / 625 : ℕ) : ℤ) - (n : ℤ)) *
        ((1 + 1 / 100 : ℝ) ^ n / (1 / 100 : ℝ) ^ (n / 625)) := by
  classical
  have hp3 : 3 ≤ p := by
    have : 24 ≤ n.factorial := by
      calc 24 = Nat.factorial 4 := by decide
        _ ≤ n.factorial := Nat.factorial_le hn
    omega
  set m := n / 625
  let E_sparse := (Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M =>
    ∃ a : Fin n → ZMod p, (∃ j, a j ≠ 0) ∧
      (Finset.univ.filter (fun j => a j ≠ 0)).card ≤ m ∧
      ∀ i : Fin n, ∑ j : Fin n, Audit.A2790.signVec (p := p) (M i) j * a j = 0)
  let K2 := (Finset.Icc n (n * n)).filter (fun k : ℕ => 100 / Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)))
  -- Every M whose rowSpace lies in combGrassmannian n p k (k in K2) belongs to E_sparse
  have hmem_sparse : ∀ k ∈ K2, ∀ V ∈ Audit.A2790.combGrassmannian n p k,
      ∀ M : Fin n → Fin n → Bool, rowSpace n p M = V → M ∈ E_sparse := by
    intro k hk V hV M hM
    have hk_ge := (Finset.mem_filter.mp hk).2
    rw [mem_combGrassmannian_iff] at hV
    obtain ⟨hnt, hgt, _⟩ := hV
    obtain ⟨a, ha_nz, hV_iff, hb_iff⟩ := hyperplane_integer_normal (by omega) hp_big V hnt
    set s := (Finset.univ.filter (fun j : Fin n => a j ≠ 0)).card
    have hprob_gt : 50 / Real.sqrt (n : ℝ) <
        (((Finset.univ : Finset (Fin n → Bool)).filter
          (fun b => ∑ j : Fin n, (if b j then (1 : ℤ) else -1) * a j = 0)).card : ℝ) / (2 : ℝ) ^ n := by
      have hcard_eq : ((Finset.univ : Finset (Fin n → Bool)).filter
          (fun b => ∑ j : Fin n, (if b j then (1 : ℤ) else -1) * a j = 0)).card =
          ((Audit.A2790.pmCube n p).filter (· ∈ V)).card := by
        refine Finset.card_bij (fun b _ => Audit.A2790.signVec (p := p) b) ?_ ?_ ?_
        · intro b hb
          refine Finset.mem_filter.mpr ⟨?_, (hb_iff b).mpr (Finset.mem_filter.mp hb).2⟩
          simp only [Audit.A2790.pmCube, Finset.mem_filter, Finset.mem_univ, true_and, Audit.A2790.signVec]
          intro j; cases b j <;> simp
        · intro b₁ _ b₂ _ heq; exact signVec_injective hp3 heq
        · intro x hx
          have ⟨hpm, hxV⟩ := Finset.mem_filter.mp hx
          have hpm' := (Finset.mem_filter.mp hpm).2
          let b : Fin n → Bool := fun j => decide (x j = 1)
          have hbx : Audit.A2790.signVec (p := p) b = x := by
            funext j
            rcases hpm' j with h1 | hm1
            · simp [b, Audit.A2790.signVec, h1]
            · have hne1 : x j ≠ 1 := by
                rw [hm1]; exact (zmod_one_ne_neg_one hp3).symm
              simp only [b, Audit.A2790.signVec, decide_eq_false hne1, Bool.false_eq_true, ↓reduceIte, hm1]
          exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hb_iff b).mp (hbx.symm ▸ hxV)⟩, hbx⟩
      rw [hcard_eq]
      have h2inv : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / (n : ℝ))) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (1 : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ n)
        linarith
      have hpow_split : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - 1 / (n : ℝ)) / (2 : ℝ) ^ n =
          (2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have h1 := div_lt_div_of_pos_right hgt (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
      rw [hpow_split] at h1
      have h2 : 50 / Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) := by
        calc 50 / Real.sqrt (n : ℝ)
            = (1 / 2 : ℝ) * (100 / Real.sqrt (n : ℝ)) := by ring
          _ ≤ (2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) :=
              mul_le_mul h2inv hk_ge (by positivity) (by positivity)
      have hgt' : (2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) <
          (((Audit.A2790.pmCube n p).filter (· ∈ V)).card : ℝ) / (2 : ℝ) ^ n := by
        convert h1 using 2
      exact lt_of_le_of_lt h2 hgt'
    have helo := erdos_littlewood_offord_int a
    have hlt : 50 / Real.sqrt (n : ℝ) < 2 / Real.sqrt ((s : ℝ) + 1) := lt_of_lt_of_le hprob_gt helo
    have hs_le : s ≤ m := by
      have hn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hs_pos : (0 : ℝ) < Real.sqrt ((s : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [div_lt_div_iff₀ hn_pos hs_pos] at hlt
      have hsq : (25 * Real.sqrt ((s : ℝ) + 1)) ^ 2 < (Real.sqrt (n : ℝ)) ^ 2 := by
        have h25 : 25 * Real.sqrt ((s : ℝ) + 1) < Real.sqrt (n : ℝ) := by linarith
        exact pow_lt_pow_left₀ h25 (by positivity) (by decide)
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
      have hnat : 625 * (s + 1) < n := by
        have : (625 : ℝ) * ((s : ℝ) + 1) < (n : ℝ) := by linarith
        exact_mod_cast this
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (a j : ZMod p), ha_nz, ?_, ?_⟩
    · have hsub : Finset.univ.filter (fun j : Fin n => (a j : ZMod p) ≠ 0) ⊆
          Finset.univ.filter (fun j : Fin n => a j ≠ 0) := by
        intro j hj
        have hne := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hne (by rw [h0, Int.cast_zero])⟩
      exact le_trans (Finset.card_le_card hsub) hs_le
    · intro i
      have hmemV : Audit.A2790.signVec (p := p) (M i) ∈ V := by
        rw [← hM]; exact Submodule.subset_span (Set.mem_range_self i)
      exact (hV_iff _).mp hmemV
  -- Disjointness across (k, V) since each M has a unique rowSpace V, and each V belongs to at most one k
  have hdisj_k : Set.PairwiseDisjoint (K2 : Set ℕ) (fun k => Audit.A2790.combGrassmannian n p k) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro V hV1 hV2
    rw [mem_combGrassmannian_iff] at hV1 hV2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (k₁ : ℝ) / (n : ℝ) ≤ (k₂ : ℝ) / (n : ℝ) - 1 / (n : ℝ) := by
        rw [← sub_div, div_le_div_iff_of_pos_right hn_pos]
        have : k₁ + 1 ≤ k₂ := hlt
        have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast this
        linarith
      have hpow : (2 : ℝ) ^ ((k₁ : ℝ) / (n : ℝ)) ≤ (2 : ℝ) ^ ((k₂ : ℝ) / (n : ℝ) - 1 / (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      linarith [hV1.2.2, hV2.2.1]
    · have hle : (k₂ : ℝ) / (n : ℝ) ≤ (k₁ : ℝ) / (n : ℝ) - 1 / (n : ℝ) := by
        rw [← sub_div, div_le_div_iff_of_pos_right hn_pos]
        have : k₂ + 1 ≤ k₁ := hgt
        have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast this
        linarith
      have hpow : (2 : ℝ) ^ ((k₂ : ℝ) / (n : ℝ)) ≤ (2 : ℝ) ^ ((k₁ : ℝ) / (n : ℝ) - 1 / (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      linarith [hV2.2.2, hV1.2.1]
  have hsum_card : ∑ k ∈ K2, ∑ V ∈ Audit.A2790.combGrassmannian n p k,
      ((Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)).card ≤
      E_sparse.card := by
    have hV_disj : ∀ k, Set.PairwiseDisjoint (Audit.A2790.combGrassmannian n p k : Set _)
        (fun V => (Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)) := by
      intro _ V₁ _ V₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro M h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have h1 : ∀ k, ∑ V ∈ Audit.A2790.combGrassmannian n p k,
        ((Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)).card =
        ((Audit.A2790.combGrassmannian n p k).biUnion fun V =>
          (Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)).card :=
      fun k => (Finset.card_biUnion (hV_disj k)).symm
    simp_rw [h1]
    have hK_disj : Set.PairwiseDisjoint (K2 : Set ℕ) (fun k =>
        (Audit.A2790.combGrassmannian n p k).biUnion fun V =>
          (Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro M h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨V₁, hV1, hM1⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨V₂, hV2, hM2⟩
      have hEq : V₁ = V₂ := (Finset.mem_filter.mp hM1).2.symm.trans (Finset.mem_filter.mp hM2).2
      subst hEq
      exact Finset.disjoint_left.mp (hdisj_k hk₁ hk₂ hne) hV1 hV2
    rw [← Finset.card_biUnion hK_disj]
    refine Finset.card_le_card ?_
    intro M hM
    rcases Finset.mem_biUnion.mp hM with ⟨k, hk, hM'⟩
    rcases Finset.mem_biUnion.mp hM' with ⟨V, hV, hMV⟩
    exact hmem_sparse k hk V hV M (Finset.mem_filter.mp hMV).2
  have hcast : ∑ k ∈ K2, ∑ V ∈ Audit.A2790.combGrassmannian n p k, Audit.A2790.probAV n p V ≤
      (E_sparse.card : ℝ) / (2 : ℝ) ^ (n * n) := by
    have h1 : (∑ k ∈ K2, ∑ V ∈ Audit.A2790.combGrassmannian n p k,
        (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)).card : ℝ)) ≤
        (E_sparse.card : ℝ) := by exact_mod_cast hsum_card
    have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n * n))
    rw [Finset.sum_div] at hdiv
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) hdiv
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun V _ => ?_
    unfold Audit.A2790.probAV rowSpace
    congr 2
  have hsp := sparse_kernel_prob_le (n := n) (p := p) hp3 m (Nat.div_le_self n 625)
  have hbt := binomial_tail_le n m (t := 1 / 100) (by norm_num) (by norm_num)
  exact le_trans hcast (le_trans hsp (mul_le_mul_of_nonneg_left hbt (by positivity)))

/- ============================================================
   Part 2: Elementary Gram-Hadamard & Hermite Unimodular Basis
   ============================================================ -/

noncomputable def vecNormSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, v i ^ 2

noncomputable def vecNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (vecNormSq v)

lemma vecNormSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

lemma vecNorm_sq {n : ℕ} (v : Fin n → ℝ) : vecNorm v ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

lemma vecNormSq_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) : vecNormSq v = 0 ↔ v = 0 := by
  unfold vecNormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h; funext i; exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  · intro h i _; rw [h, Pi.zero_apply, zero_pow (by decide)]

lemma vecNorm_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) : vecNorm v = 0 ↔ v = 0 := by
  unfold vecNorm
  rw [Real.sqrt_eq_zero (vecNormSq_nonneg v), vecNormSq_eq_zero_iff]

lemma vecNormSq_pos_iff {n : ℕ} (v : Fin n → ℝ) : 0 < vecNormSq v ↔ v ≠ 0 := by
  constructor
  · intro h h0; rw [h0, (vecNormSq_eq_zero_iff 0).mpr rfl] at h; exact lt_irrefl 0 h
  · intro h; exact lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm (mt (vecNormSq_eq_zero_iff v).mp h))

lemma vecNorm_pos_iff {n : ℕ} (v : Fin n → ℝ) : 0 < vecNorm v ↔ v ≠ 0 := by
  unfold vecNorm
  rw [Real.sqrt_pos, vecNormSq_pos_iff]

lemma vecNormSq_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) : vecNormSq (c • v) = c ^ 2 * vecNormSq v := by
  unfold vecNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma vecNorm_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) : vecNorm (c • v) = |c| * vecNorm v := by
  unfold vecNorm
  rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma abs_apply_le_vecNorm {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ vecNorm v := by
  have h1 : v i ^ 2 ≤ vecNormSq v :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : |v i| ^ 2 ≤ vecNorm v ^ 2 := by rw [sq_abs, vecNorm_sq]; exact h1
  exact le_of_sq_le_sq h2 (vecNorm_nonneg v)

lemma vecNormSq_dot {n : ℕ} (v : Fin n → ℝ) : dotProduct v v = vecNormSq v := by
  unfold dotProduct vecNormSq
  refine Finset.sum_congr rfl fun i _ => by ring

lemma vecNormSq_sub_smul {n : ℕ} (v u : Fin n → ℝ) (t : ℝ) :
    vecNormSq (v - t • u) = vecNormSq v - 2 * t * dotProduct v u + t ^ 2 * vecNormSq u := by
  unfold vecNormSq dotProduct
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma vecNormSq_add_orth {n : ℕ} (v u : Fin n → ℝ) (horth : dotProduct v u = 0) :
    vecNormSq (v + u) = vecNormSq v + vecNormSq u := by
  have h1 := vecNormSq_sub_smul v u (-1)
  have h2 : v - (-1 : ℝ) • u = v + u := by ext i; simp
  rw [h2, horth] at h1
  linarith

noncomputable def orthProj {n : ℕ} (u v : Fin n → ℝ) : Fin n → ℝ :=
  v - (dotProduct v u / vecNormSq u) • u

lemma orthProj_dot {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) (v : Fin n → ℝ) :
    dotProduct (orthProj u v) u = 0 := by
  have hne : vecNormSq u ≠ 0 := ((vecNormSq_pos_iff u).mpr hu).ne'
  unfold orthProj
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, vecNormSq_dot, div_mul_cancel₀ _ hne, sub_self]

lemma orthProj_normSq_le {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) (v : Fin n → ℝ) :
    vecNormSq (orthProj u v) ≤ vecNormSq v := by
  unfold orthProj
  rw [vecNormSq_sub_smul]
  have hpos : 0 < vecNormSq u := (vecNormSq_pos_iff u).mpr hu
  have heq : 2 * (dotProduct v u / vecNormSq u) * dotProduct v u -
      (dotProduct v u / vecNormSq u) ^ 2 * vecNormSq u =
      (dotProduct v u) ^ 2 / vecNormSq u := by
    field_simp [hpos.ne']; ring
  have hnn : 0 ≤ (dotProduct v u) ^ 2 / vecNormSq u := div_nonneg (sq_nonneg _) hpos.le
  linarith

lemma orthProj_norm_le {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) (v : Fin n → ℝ) :
    vecNorm (orthProj u v) ≤ vecNorm v :=
  Real.sqrt_le_sqrt (orthProj_normSq_le hu v)

lemma orthProj_add {n : ℕ} (u v₁ v₂ : Fin n → ℝ) :
    orthProj u (v₁ + v₂) = orthProj u v₁ + orthProj u v₂ := by
  funext i
  simp only [orthProj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_dotProduct,
    add_div, add_mul]
  ring

lemma orthProj_smul {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (v : Fin n → ℝ) :
    orthProj u (c • v) = c • orthProj u v := by
  funext i
  simp only [orthProj, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, smul_dotProduct, mul_div_assoc]
  ring

lemma orthProj_self {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) : orthProj u u = 0 := by
  funext i
  have hne : vecNormSq u ≠ 0 := ((vecNormSq_pos_iff u).mpr hu).ne'
  simp only [orthProj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecNormSq_dot, div_self hne,
    one_mul, sub_self, Pi.zero_apply]

lemma orthProj_sum {ι : Type*} {n : ℕ} (u : Fin n → ℝ) (s : Finset ι) (f : ι → Fin n → ℝ) :
    orthProj u (∑ i ∈ s, f i) = ∑ i ∈ s, orthProj u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext i; simp [orthProj]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, orthProj_add, ih]

noncomputable def gramDet {m n : ℕ} (v : Fin m → Fin n → ℝ) : ℝ :=
  (Matrix.of v * (Matrix.of v).transpose).det

lemma gramDet_mul_left {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → Fin n → ℝ) :
    gramDet (fun i => ∑ j : Fin m, A i j • v j) = A.det ^ 2 * gramDet v := by
  unfold gramDet
  have hmat : Matrix.of (fun i => ∑ j : Fin m, A i j • v j) = A * Matrix.of v := by
    ext i k
    simp only [Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
  rw [hmat, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of v),
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

lemma gramDet_square {m : ℕ} (v : Fin m → Fin m → ℝ) :
    gramDet v = (Matrix.of v).det ^ 2 := by
  unfold gramDet
  rw [Matrix.det_mul, Matrix.det_transpose, sq]

lemma gramDet_cons_proj {m n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) (w : Fin m → Fin n → ℝ) :
    gramDet (Fin.cons u w) = vecNormSq u * gramDet (fun i => orthProj u (w i)) := by
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j =>
      Fin.cases (if j = 0 then 1 else 0)
        (fun i' => Fin.cases (-(dotProduct (w i') u / vecNormSq u))
          (fun j' => if i' = j' then 1 else 0) j) i
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl (ne_of_lt hij)
      | succ j' => simp [L]
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (not_lt.mpr (Fin.zero_le _))
      | succ j' =>
        have hlt : i' < j' := Fin.succ_lt_succ_iff.mp hij
        simp [L, hlt.ne]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_lowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    cases i using Fin.cases <;> simp [L]
  have hL_mul : (fun i => ∑ j : Fin (m + 1), L i j • Fin.cons u w j) =
      Fin.cons u (fun i => orthProj u (w i)) := by
    funext i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_succ]
      have hrest : ∑ j : Fin m, L 0 j.succ • w j = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [L]
      simp [L, hrest]
    | succ i' =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_succ, Fin.cons_zero]
      have h1 : L i'.succ 0 = -(dotProduct (w i') u / vecNormSq u) := by simp [L]
      have h2 : ∑ j : Fin m, L i'.succ j.succ • w j = w i' := by
        rw [Finset.sum_eq_single i']
        · simp [L]
        · intro j _ hne; simp [L, hne.symm]
        · intro hi; exact absurd (Finset.mem_univ i') hi
      rw [h1, h2]
      funext k
      simp only [orthProj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hgd := gramDet_mul_left L (Fin.cons u w)
  rw [hL_mul, hL_det, one_pow, one_mul] at hgd
  rw [← hgd]
  unfold gramDet
  set M := Matrix.of (Fin.cons u (fun i => orthProj u (w i)))
  set G := M * M.transpose
  have hG00 : G 0 0 = vecNormSq u := by
    dsimp only [G, M]
    rw [Matrix.mul_apply, ← vecNormSq_dot]
    refine Finset.sum_congr rfl fun k _ => by simp
  have hG0s : ∀ j : Fin m, G 0 j.succ = 0 := by
    intro j
    dsimp only [G, M]
    rw [Matrix.mul_apply]
    have hdot := orthProj_dot hu (w j)
    unfold dotProduct at hdot
    calc ∑ k : Fin n, u k * orthProj u (w j) k
        = ∑ k : Fin n, orthProj u (w j) k * u k := Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = 0 := hdot
  have hGsub : G.submatrix Fin.succ Fin.succ =
      Matrix.of (fun i => orthProj u (w i)) * (Matrix.of (fun i => orthProj u (w i))).transpose := by
    ext i j
    simp only [Matrix.submatrix_apply, G, M, Matrix.mul_apply, Matrix.of_apply,
      Matrix.transpose_apply, Fin.cons_succ]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hrest0 : ∑ j : Fin m, (-1 : ℝ) ^ j.succ.val * G 0 j.succ *
      (G.submatrix Fin.succ j.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hG0s j, mul_zero, zero_mul]
  rw [hrest0, add_zero, hG00]
  have hsub0 : (0 : Fin (m + 1)).succAbove = Fin.succ := by
    funext i; rfl
  rw [hsub0, hGsub]
  simp

lemma gramDet_nonneg : ∀ {m n : ℕ} (v : Fin m → Fin n → ℝ), 0 ≤ gramDet v
  | 0, _, _ => by unfold gramDet; simp
  | _ + 1, _, v => by
    by_cases h0 : v 0 = 0
    · unfold gramDet
      have hrow0 : ∀ j, (Matrix.of v * (Matrix.of v).transpose) 0 j = 0 := by
        intro j; rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ => by simp [h0]
      rw [Matrix.det_eq_zero_of_row_eq_zero 0 hrow0]
    · have hv : v = Fin.cons (v 0) (fun i => v i.succ) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hv, gramDet_cons_proj h0]
      exact mul_nonneg (vecNormSq_nonneg _) (gramDet_nonneg _)

lemma hadamard_gramDet : ∀ {m n : ℕ} (v : Fin m → Fin n → ℝ),
    gramDet v ≤ ∏ i : Fin m, vecNormSq (v i)
  | 0, _, _ => by unfold gramDet; simp
  | _ + 1, _, v => by
    by_cases h0 : v 0 = 0
    · have hgd0 : gramDet v = 0 := by
        unfold gramDet
        refine Matrix.det_eq_zero_of_row_eq_zero 0 fun j => ?_
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ => by simp [h0]
      rw [hgd0]
      exact Finset.prod_nonneg fun _ _ => vecNormSq_nonneg _
    · have hv : v = Fin.cons (v 0) (fun i => v i.succ) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hv, gramDet_cons_proj h0, Fin.prod_univ_succ]
      refine mul_le_mul_of_nonneg_left ?_ (vecNormSq_nonneg _)
      exact le_trans (hadamard_gramDet _)
        (finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => vecNormSq_nonneg _)
          (fun i _ => orthProj_normSq_le h0 (v i.succ)))

lemma gramDet_pos_of_linearIndependent : ∀ {m n : ℕ} {v : Fin m → Fin n → ℝ},
    LinearIndependent ℝ v → 0 < gramDet v
  | 0, _, _, _ => by unfold gramDet; simp
  | _ + 1, _, v, hli => by
    have h0 : v 0 ≠ 0 := hli.ne_zero 0
    have hv : v = Fin.cons (v 0) (fun i => v i.succ) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [hv, gramDet_cons_proj h0]
    refine mul_pos ((vecNormSq_pos_iff _).mpr h0) (gramDet_pos_of_linearIndependent ?_)
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc i
    have hcomb : ∑ j : Fin _, c j • v j.succ -
        (∑ j : Fin _, c j * (dotProduct (v j.succ) (v 0) / vecNormSq (v 0))) • v 0 = 0 := by
      rw [← hc]
      funext k
      simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, orthProj,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    let c' : Fin _ → ℝ := Fin.cons (-(∑ j, c j * (dotProduct (v j.succ) (v 0) / vecNormSq (v 0)))) c
    have hc' : ∑ j, c' j • v j = 0 := by
      rw [Fin.sum_univ_succ]
      dsimp only [c']
      rw [Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [neg_smul, neg_add_eq_sub]
      exact hcomb
    have := hli c' hc' i.succ
    simpa [c'] using this

lemma linearIndependent_of_gramDet_pos {m n : ℕ} {v : Fin m → Fin n → ℝ} (hpos : 0 < gramDet v) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  have hzero : gramDet v = 0 := by
    let G := Matrix.of v * (Matrix.of v).transpose
    have hmul : Matrix.vecMul c G = 0 := by
      funext j
      simp only [Matrix.vecMul, dotProduct, G, Matrix.mul_apply, Matrix.of_apply,
        Matrix.transpose_apply, Pi.zero_apply]
      calc ∑ i : Fin m, c i * ∑ k : Fin n, v i k * v j k
          = ∑ k : Fin n, (∑ i : Fin m, c i * v i k) * v j k := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero fun k _ => by
            have hk := congrFun hc k
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
            rw [hk, zero_mul]
    have hdet0 : G.det = 0 := by
      by_contra hdn
      have hinv : Matrix.vecMul (Matrix.vecMul c G) G⁻¹ = c := by
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hdn),
          Matrix.vecMul_one]
      rw [hmul, Matrix.zero_vecMul] at hinv
      exact hi₀ (congrFun hinv.symm i₀)
    exact hdet0
  linarith

lemma gramDet_cramer_coord {m n : ℕ} {b : Fin m → Fin n → ℝ} (hli : LinearIndependent ℝ b)
    (c : Fin m → ℝ) (i : Fin m) :
    |c i| * Real.sqrt (gramDet b) ≤
      vecNorm (∑ j : Fin m, c j • b j) * ∏ j ∈ Finset.univ.erase i, vecNorm (b j) := by
  set x := ∑ j : Fin m, c j • b j
  let A : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun r s => if r = i then c s else if r = s then 1 else 0
  have hA_mul : (fun r => ∑ s : Fin m, A r s • b s) = Function.update b i x := by
    funext r
    by_cases hr : r = i
    · subst hr; simp [A, x]
    · simp only [Function.update_of_ne hr]
      rw [Finset.sum_eq_single r]
      · simp [A, hr]
      · intro s _ hs; simp [A, hr, hs.symm]
      · intro h; exact absurd (Finset.mem_univ r) h
  have hA_det : A.det = c i := by
    rw [Matrix.det_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
    · simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have h1 : A i i = c i := by simp [A]
      have h2 : ∏ j ∈ Finset.univ.erase i, A j j = 1 :=
        Finset.prod_eq_one fun j hj => by simp [A, (Finset.mem_erase.mp hj).1]
      rw [h1, h2, mul_one]
    · intro σ _ hσ1
      have hex : ∃ j : Fin m, j ≠ i ∧ σ j ≠ j := by
        by_contra hall
        push Not at hall
        apply hσ1
        refine Equiv.ext fun j => ?_
        simp only [Equiv.Perm.coe_one, id_eq]
        by_cases hji : j = i
        · subst hji
          by_contra hne
          have h1 := hall (σ j) hne
          exact hne (σ.injective h1)
        · exact hall j hji
      obtain ⟨j, hji, hσj⟩ := hex
      have hzero' : ∏ k : Fin m, A (σ k) k = 0 := by
        by_cases hσi : σ i = i
        · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          have hne_i : σ j ≠ i := fun h => hji (σ.injective (h.trans hσi.symm))
          simp [A, hne_i, hσj]
        · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [A, hσi]
      rw [hzero', smul_zero]
    · intro h; exact absurd (Finset.mem_univ 1) h
  have hgd := gramDet_mul_left A b
  rw [hA_mul, hA_det] at hgd
  have hhad := hadamard_gramDet (Function.update b i x)
  rw [hgd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hhad
  have hupd0 : vecNormSq (Function.update b i x i) = vecNormSq x := by simp
  have hupd_rest : ∏ j ∈ Finset.univ.erase i, vecNormSq (Function.update b i x j) =
      ∏ j ∈ Finset.univ.erase i, vecNormSq (b j) :=
    Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  rw [hupd0, hupd_rest] at hhad
  have hsq : (|c i| * Real.sqrt (gramDet b)) ^ 2 ≤
      (vecNorm x * ∏ j ∈ Finset.univ.erase i, vecNorm (b j)) ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt (gramDet_nonneg b), mul_pow, vecNorm_sq, ← Finset.prod_pow]
    have hprod_sq : ∏ j ∈ Finset.univ.erase i, vecNorm (b j) ^ 2 =
        ∏ j ∈ Finset.univ.erase i, vecNormSq (b j) :=
      Finset.prod_congr rfl fun j _ => vecNorm_sq (b j)
    rw [hprod_sq]
    exact hhad
  exact le_of_sq_le_sq hsq (mul_nonneg (vecNorm_nonneg _) (Finset.prod_nonneg fun _ _ => vecNorm_nonneg _))

lemma exists_unimodular_first_row : ∀ {m : ℕ} (c : Fin (m + 1) → ℤ),
    (∀ d : ℤ, (∀ i, d ∣ c i) → |d| = 1) →
    ∃ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ, U 0 = c ∧ |U.det| = 1
  | 0, c, hprim => by
    refine ⟨Matrix.of fun _ _ => c 0, by funext j; fin_cases j; rfl, ?_⟩
    rw [Matrix.det_fin_one]
    exact hprim (c 0) fun i => by fin_cases i; exact dvd_rfl
  | m + 1, c, hprim => by
    set d : ℕ := (Finset.univ : Finset (Fin (m + 1))).gcd (fun i => (c i.succ).natAbs)
    by_cases hd0 : d = 0
    · have hrest0 : ∀ i : Fin (m + 1), c i.succ = 0 := by
        intro i
        have hdvd : d ∣ (c i.succ).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
        rw [hd0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
        exact hdvd
      have hc0_unit : |c 0| = 1 := hprim (c 0) fun i => by
        cases i using Fin.cases with
        | zero => exact dvd_rfl
        | succ i' => rw [hrest0 i']; exact dvd_zero _
      let U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
        Matrix.of fun i j => if i = 0 then c j else if i = j then 1 else 0
      refine ⟨U, by funext j; simp [U], ?_⟩
      have htri : U.BlockTriangular id := by
        intro i j hij
        change j < i at hij
        cases i using Fin.cases with
        | zero => exact absurd hij (not_lt.mpr (Fin.zero_le _))
        | succ i' =>
          have hne : i'.succ ≠ j := (ne_of_lt hij).symm
          simp [U, Fin.succ_ne_zero, hne]
      rw [Matrix.det_of_upperTriangular htri, Fin.prod_univ_succ]
      have hrest1 : ∏ i : Fin (m + 1), U i.succ i.succ = 1 :=
        Finset.prod_eq_one fun i _ => by simp [U, Fin.succ_ne_zero]
      rw [hrest1, mul_one]
      simpa [U] using hc0_unit
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      have hd_dvd : ∀ i : Fin (m + 1), (d : ℤ) ∣ c i.succ := by
        intro i
        have h1 : d ∣ (c i.succ).natAbs :=
          Finset.gcd_dvd (f := fun i : Fin (m + 1) => (c i.succ).natAbs) (Finset.mem_univ i)
        exact Int.ofNat_dvd_left.mpr h1
      let c' : Fin (m + 1) → ℤ := fun i => c i.succ / (d : ℤ)
      have hc'_mul : ∀ i : Fin (m + 1), (d : ℤ) * c' i = c i.succ := fun i =>
        Int.mul_ediv_cancel' (hd_dvd i)
      have hc'_prim : ∀ k : ℤ, (∀ i, k ∣ c' i) → |k| = 1 := by
        intro k hk
        have hkd : ∀ i : Fin (m + 1), k.natAbs * d ∣ (c i.succ).natAbs := by
          intro i
          obtain ⟨q, hq⟩ := hk i
          have h1 : c i.succ = (k * (d : ℤ)) * q := by rw [← hc'_mul i, hq]; ring
          have h2 : (c i.succ).natAbs = k.natAbs * d * q.natAbs := by
            rw [h1, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
          exact ⟨q.natAbs, h2⟩
        have hdvd_d : k.natAbs * d ∣ d :=
          Finset.dvd_gcd (f := fun i : Fin (m + 1) => (c i.succ).natAbs) fun i _ => hkd i
        have hle : k.natAbs * d ≤ d := Nat.le_of_dvd hd_pos hdvd_d
        have hk1 : k.natAbs = 1 := by
          have hkne : k.natAbs ≠ 0 := by
            intro hk0
            have h0 : k = 0 := Int.natAbs_eq_zero.mp hk0
            have hall0 : ∀ i : Fin (m + 1), c i.succ = 0 := fun i => by
              have := hk i; rw [h0, zero_dvd_iff] at this; rw [← hc'_mul i, this, mul_zero]
            have : d = 0 := by
              have h1 : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))), (c i.succ).natAbs = 0 :=
                fun i _ => by rw [hall0 i, Int.natAbs_zero]
              simpa [d] using Finset.gcd_eq_zero_iff.mpr h1
            exact hd0 this
          have hle1 : k.natAbs ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa using hle) hd_pos
          omega
        have : |k| = (k.natAbs : ℤ) := Int.abs_eq_natAbs k
        omega
      obtain ⟨V, hV0, hVdet⟩ := exists_unimodular_first_row c' hc'_prim
      have hcop : Int.gcd (c 0) (d : ℤ) = 1 := by
        set g := Int.gcd (c 0) (d : ℤ)
        have hg_all : ∀ j : Fin (m + 2), (g : ℤ) ∣ c j := by
          intro j
          cases j using Fin.cases with
          | zero => exact Int.gcd_dvd_left (c 0) (d : ℤ)
          | succ i => exact dvd_trans (Int.gcd_dvd_right (c 0) (d : ℤ)) (hd_dvd i)
        have hg1 := hprim (g : ℤ) hg_all
        have : ((g : ℤ)) = 1 := by rwa [abs_of_nonneg (Nat.cast_nonneg g)] at hg1
        exact_mod_cast this
      have hbez := Int.gcd_eq_gcd_ab (c 0) (d : ℤ)
      rw [hcop] at hbez
      set a : ℤ := Int.gcdA (c 0) (d : ℤ)
      set b : ℤ := Int.gcdB (c 0) (d : ℤ)
      let U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases (c 0) (fun j' => (d : ℤ) * V 0 j') j)
            (fun i' => Fin.cases (Fin.cases (-b) (fun j' => a * V 0 j') j)
              (fun i'' => Fin.cases 0 (fun j' => V i''.succ j') j) i') i
      refine ⟨U, ?_, ?_⟩
      · funext j
        cases j using Fin.cases with
        | zero => simp [U]
        | succ j' =>
          simp only [U, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hV0]
          exact hc'_mul j'
      · rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have hrest0 : ∑ i : Fin m, (-1 : ℤ) ^ i.succ.succ.val * U i.succ.succ 0 *
            (U.submatrix i.succ.succ.succAbove Fin.succ).det = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [U]
        rw [hrest0, add_zero]
        have hsub0 : (U.submatrix (0 : Fin (m + 2)).succAbove Fin.succ).det = a * V.det := by
          have heq : U.submatrix (0 : Fin (m + 2)).succAbove Fin.succ =
              Matrix.updateRow V 0 (a • V 0) := by
            ext i j
            cases i using Fin.cases with
            | zero =>
              have h0 : (0 : Fin (m + 2)).succAbove 0 = (0 : Fin (m + 1)).succ := rfl
              simp only [Matrix.submatrix_apply, Matrix.updateRow_apply, h0, U, Matrix.of_apply,
                Fin.cases_succ, Fin.cases_zero, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
            | succ i' =>
              have hs : (0 : Fin (m + 2)).succAbove i'.succ = i'.succ.succ := rfl
              simp only [Matrix.submatrix_apply, Matrix.updateRow_apply, hs, U, Matrix.of_apply,
                Fin.cases_succ, Fin.cases_zero, Fin.succ_ne_zero, ↓reduceIte]
          rw [heq, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
        have hsub1 : (U.submatrix (1 : Fin (m + 2)).succAbove Fin.succ).det = (d : ℤ) * V.det := by
          have heq : U.submatrix (1 : Fin (m + 2)).succAbove Fin.succ =
              Matrix.updateRow V 0 ((d : ℤ) • V 0) := by
            ext i j
            cases i using Fin.cases with
            | zero =>
              have h0 : (1 : Fin (m + 2)).succAbove 0 = 0 := by rfl
              simp [U, h0, Matrix.updateRow_apply]
            | succ i' =>
              have hs : (1 : Fin (m + 2)).succAbove i'.succ = i'.succ.succ := by
                simp [Fin.succAbove]
              simp [U, hs, Matrix.updateRow_apply]
          rw [heq, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
        have hU00 : U 0 0 = c 0 := by simp only [U, Matrix.of_apply, Fin.cases_zero]
        have hU10 : U (0 : Fin (m + 1)).succ 0 = -b := by
          simp only [U, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
        have h1eq : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
        rw [h1eq] at hU10 ⊢
        rw [hU00, hU10, hsub0, hsub1]
        have hval : (-1 : ℤ) ^ (0 : Fin (m + 2)).val * c 0 * (a * V.det) +
            (-1 : ℤ) ^ (1 : Fin (m + 2)).val * -b * ((d : ℤ) * V.det) = V.det := by
          have h0v : (0 : Fin (m + 2)).val = 0 := rfl
          have h1v : (1 : Fin (m + 2)).val = 1 := rfl
          rw [h0v, h1v]
          rw [Nat.cast_one] at hbez
          linear_combination -V.det * hbez
        rw [hval, hVdet]

lemma exists_shortest_lattice_vec {m n : ℕ} {b : Fin (m + 1) → Fin n → ℝ}
    (hli : LinearIndependent ℝ b) :
    ∃ c₀ : Fin (m + 1) → ℤ, c₀ ≠ 0 ∧
      (∀ d : ℤ, (∀ i, d ∣ c₀ i) → |d| = 1) ∧
      ∀ c : Fin (m + 1) → ℤ, c ≠ 0 →
        vecNorm (∑ i, (c₀ i : ℝ) • b i) ≤ vecNorm (∑ i, (c i : ℝ) • b i) := by
  classical
  set R := vecNorm (b 0)
  have hgd_pos : 0 < Real.sqrt (gramDet b) := Real.sqrt_pos.mpr (gramDet_pos_of_linearIndependent hli)
  let M_bd : Fin (m + 1) → ℕ := fun i =>
    Nat.ceil (R * (∏ j ∈ Finset.univ.erase i, vecNorm (b j)) / Real.sqrt (gramDet b))
  let Box : Finset (Fin (m + 1) → ℤ) :=
    Fintype.piFinset fun i => Finset.Icc (-(M_bd i : ℤ)) (M_bd i : ℤ)
  let Cands := Box.filter (fun c => c ≠ 0)
  have he0_mem : Pi.single (0 : Fin (m + 1)) (1 : ℤ) ∈ Cands := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
    · refine Finset.mem_Icc.mpr ?_
      by_cases hi : i = 0
      · subst hi
        have hM0 : 1 ≤ M_bd 0 := by
          have h1 : (1 : ℝ) ≤ R * (∏ j ∈ Finset.univ.erase 0, vecNorm (b j)) / Real.sqrt (gramDet b) := by
            rw [one_le_div hgd_pos]
            have hhad := hadamard_gramDet b
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 0)] at hhad
            have hsq : Real.sqrt (gramDet b) ^ 2 ≤
                (R * ∏ j ∈ Finset.univ.erase 0, vecNorm (b j)) ^ 2 := by
              rw [Real.sq_sqrt (gramDet_nonneg b), mul_pow, vecNorm_sq, ← Finset.prod_pow]
              have hp : ∏ j ∈ Finset.univ.erase 0, vecNorm (b j) ^ 2 =
                  ∏ j ∈ Finset.univ.erase 0, vecNormSq (b j) :=
                Finset.prod_congr rfl fun j _ => vecNorm_sq (b j)
              rw [hp]; exact hhad
            exact le_of_sq_le_sq hsq (mul_nonneg (vecNorm_nonneg _) (Finset.prod_nonneg fun _ _ => vecNorm_nonneg _))
          exact Nat.one_le_iff_ne_zero.mpr (by
            intro h0
            have hle := Nat.ceil_eq_zero.mp h0
            linarith)
        simp only [Pi.single_eq_same]; omega
      · simp only [Pi.single_eq_of_ne hi]; omega
    · intro h0; have := congrFun h0 0; simp at this
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
    Finset.exists_min_image Cands (fun c => vecNorm (∑ i, (c i : ℝ) • b i)) ⟨_, he0_mem⟩
  have hc₀_ne : c₀ ≠ 0 := (Finset.mem_filter.mp hc₀_mem).2
  have hc₀_le_all : ∀ c : Fin (m + 1) → ℤ, c ≠ 0 →
      vecNorm (∑ i, (c₀ i : ℝ) • b i) ≤ vecNorm (∑ i, (c i : ℝ) • b i) := by
    intro c hc
    by_cases hleR : vecNorm (∑ i, (c i : ℝ) • b i) ≤ R
    · have hc_in : c ∈ Cands := by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hc⟩
        have hcr := gramDet_cramer_coord hli (fun j => (c j : ℝ)) i
        have hci : |(c i : ℝ)| ≤ R * (∏ j ∈ Finset.univ.erase i, vecNorm (b j)) / Real.sqrt (gramDet b) := by
          rw [le_div_iff₀ hgd_pos]
          exact le_trans hcr (mul_le_mul_of_nonneg_right hleR (Finset.prod_nonneg fun _ _ => vecNorm_nonneg _))
        have hci_le : |(c i : ℝ)| ≤ (M_bd i : ℝ) := le_trans hci (Nat.le_ceil _)
        rw [abs_le] at hci_le
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · exact_mod_cast hci_le.1
        · exact_mod_cast hci_le.2
      exact hc₀_min c hc_in
    · push Not at hleR
      have h0le := hc₀_min _ he0_mem
      have he0_val : vecNorm (∑ i : Fin (m + 1),
          ((Pi.single (M := fun _ : Fin (m + 1) => ℤ) (0 : Fin (m + 1)) (1 : ℤ) i : ℤ) : ℝ) • b i) = R := by
        rw [Finset.sum_eq_single 0]
        · simp [R]
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [he0_val] at h0le
      linarith
  have hc₀_prim : ∀ d : ℤ, (∀ i, d ∣ c₀ i) → |d| = 1 := by
    intro d hd
    have hd_ne : d ≠ 0 := by
      intro hd0; apply hc₀_ne; funext i; exact zero_dvd_iff.mp (hd0 ▸ hd i)
    have hge1 : 1 ≤ |d| := Int.one_le_abs hd_ne
    by_contra hne1
    have hge2 : (2 : ℝ) ≤ |(d : ℝ)| := by
      have : (2 : ℤ) ≤ |d| := by omega
      exact_mod_cast this
    let c' : Fin (m + 1) → ℤ := fun i => c₀ i / d
    have hc'_mul : ∀ i, d * c' i = c₀ i := fun i => Int.mul_ediv_cancel' (hd i)
    have hc'_ne : c' ≠ 0 := by
      intro h0; apply hc₀_ne; funext i; rw [← hc'_mul i, h0, Pi.zero_apply, mul_zero]
    have hvec_eq : ∑ i, (c₀ i : ℝ) • b i = (d : ℝ) • ∑ i, (c' i : ℝ) • b i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hc'_mul i, Int.cast_mul, mul_smul]
    have hmin := hc₀_le_all c' hc'_ne
    rw [hvec_eq, vecNorm_smul] at hmin
    have hpos : 0 < vecNorm (∑ i, (c' i : ℝ) • b i) := by
      rw [vecNorm_pos_iff]
      intro h0
      have := (Fintype.linearIndependent_iff.mp hli) (fun i => (c' i : ℝ)) h0
      apply hc'_ne; funext i; exact_mod_cast this i
    nlinarith
  exact ⟨c₀, hc₀_ne, hc₀_prim, hc₀_le_all⟩

lemma hermite_reduced_basis : ∀ {m n : ℕ} (b : Fin m → Fin n → ℝ),
    LinearIndependent ℝ b →
    ∀ {R : ℝ}, 0 ≤ R →
      (∃ v_span : Fin m → Fin n → ℝ,
        (∀ j, (∃ c : Fin m → ℤ, v_span j = ∑ i, (c i : ℝ) • b i) ∧ vecNorm (v_span j) ≤ R) ∧
        LinearIndependent ℝ v_span) →
    ∃ C : Matrix (Fin m) (Fin m) ℤ,
      |C.det| = 1 ∧
      (∀ i, vecNorm (∑ j, (C i j : ℝ) • b j) ≤ (2 : ℝ) ^ m * R) ∧
      ∏ i : Fin m, vecNorm (∑ j, (C i j : ℝ) • b j) ≤
        (2 : ℝ) ^ (m * (m - 1) / 2) * Real.sqrt (gramDet b)
  | 0, _, b, _, _, _, _ => by
    refine ⟨1, by simp, fun i => Fin.elim0 i, by unfold gramDet; simp⟩
  | m + 1, n, b, hli, R, hR, ⟨v_span, hv_prop, hv_li⟩ => by
    obtain ⟨c₀, hc₀_ne, hc₀_prim, hc₀_min⟩ := exists_shortest_lattice_vec hli
    set g₀ : Fin n → ℝ := ∑ j, (c₀ j : ℝ) • b j
    have hg₀_ne : g₀ ≠ 0 := by
      intro h0
      have := (Fintype.linearIndependent_iff.mp hli) (fun j => (c₀ j : ℝ)) h0
      apply hc₀_ne; funext j; exact_mod_cast this j
    have hg₀_le_R : vecNorm g₀ ≤ R := by
      obtain ⟨c_v, hcv_eq⟩ := (hv_prop 0).1
      have hcv_ne : c_v ≠ 0 := by
        intro h0
        have : v_span 0 = 0 := by rw [hcv_eq]; simp [h0]
        exact hv_li.ne_zero 0 this
      exact le_trans (hc₀_min c_v hcv_ne) (by rw [← hcv_eq]; exact (hv_prop 0).2)
    obtain ⟨U, hU0, hUdet⟩ := exists_unimodular_first_row c₀ hc₀_prim
    let b' : Fin (m + 1) → Fin n → ℝ := fun i => ∑ j, (U i j : ℝ) • b j
    have hb'_0 : b' 0 = g₀ := by
      dsimp only [b', g₀]; refine Finset.sum_congr rfl fun j _ => by rw [congrFun hU0 j]
    have hUdet_r : |(U.map (Int.castRingHom ℝ)).det| = 1 := by
      have h1 : (U.map (Int.castRingHom ℝ)).det = (U.det : ℝ) := by
        have := RingHom.map_det (Int.castRingHom ℝ) U
        exact this.symm
      rw [h1, ← Int.cast_abs, hUdet, Int.cast_one]
    have hb'_gd : gramDet b' = gramDet b := by
      have h1 := gramDet_mul_left (U.map (Int.castRingHom ℝ)) b
      have h2 : (U.map (Int.castRingHom ℝ)).det ^ 2 = 1 := by
        rw [← sq_abs, hUdet_r, one_pow]
      rw [h2, one_mul] at h1
      exact h1
    have hb'_li : LinearIndependent ℝ b' :=
      linearIndependent_of_gramDet_pos (hb'_gd.symm ▸ gramDet_pos_of_linearIndependent hli)
    -- Every Z-combination of b is a Z-combination of b' via U.det • U.adjugate (since U.det^2 = 1)
    have hUdet_sq : U.det * U.det = 1 := by
      have : U.det ^ 2 = 1 := by rw [← sq_abs, hUdet, one_pow]
      linarith [sq U.det]
    let Uinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := U.det • U.adjugate
    have hUinv_mul : Uinv * U = 1 := by
      dsimp only [Uinv]
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hUdet_sq, one_smul]
    have hU_mul_inv : U * Uinv = 1 := by
      dsimp only [Uinv]
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hUdet_sq, one_smul]
    -- Project b' 1..m onto g₀⊥
    let p : Fin m → Fin n → ℝ := fun i => orthProj g₀ (b' i.succ)
    have hp_gd : gramDet b = vecNormSq g₀ * gramDet p := by
      rw [← hb'_gd]
      have heq : b' = Fin.cons g₀ (fun i => b' i.succ) := by
        funext i; cases i using Fin.cases with
        | zero => exact hb'_0
        | succ i' => rfl
      rw [heq, gramDet_cons_proj hg₀_ne]
    have hp_li : LinearIndependent ℝ p := by
      apply linearIndependent_of_gramDet_pos
      have hpos := gramDet_pos_of_linearIndependent hli
      rw [hp_gd] at hpos
      exact pos_of_mul_pos_right hpos (vecNormSq_nonneg g₀)
    -- Extract m linearly independent projected vectors of norm <= R from orthProj g₀ (v_span j)
    have hp_span : ∃ w_span : Fin m → Fin n → ℝ,
        (∀ j, (∃ c : Fin m → ℤ, w_span j = ∑ i, (c i : ℝ) • p i) ∧ vecNorm (w_span j) ≤ R) ∧
        LinearIndependent ℝ w_span := by
      -- First express every orthProj g₀ (v_span k) as an integer combination of p
      have hv_proj_int : ∀ k : Fin (m + 1),
          (∃ c : Fin m → ℤ, orthProj g₀ (v_span k) = ∑ i, (c i : ℝ) • p i) ∧
          vecNorm (orthProj g₀ (v_span k)) ≤ R := by
        intro k
        refine ⟨?_, le_trans (orthProj_norm_le hg₀_ne _) (hv_prop k).2⟩
        obtain ⟨c, hc⟩ := (hv_prop k).1
        let d_vec : Fin (m + 1) → ℤ := fun i => ∑ j : Fin (m + 1), c j * Uinv j i
        have hv_b' : v_span k = ∑ i : Fin (m + 1), (d_vec i : ℝ) • b' i := by
          rw [hc]
          dsimp only [b', d_vec]
          calc ∑ j : Fin (m + 1), (c j : ℝ) • b j
              = ∑ j : Fin (m + 1), (∑ l : Fin (m + 1), ((Uinv * U) j l : ℝ) • ((c j : ℝ) • b l)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hUinv_mul]
                rw [Finset.sum_eq_single j]
                · simp
                · intro l _ hlj; simp [Matrix.one_apply_ne (Ne.symm hlj)]
                · intro hj; exact absurd (Finset.mem_univ j) hj
            _ = ∑ i : Fin (m + 1), (∑ j : Fin (m + 1), ((c j * Uinv j i : ℤ) : ℝ)) •
                  ∑ l : Fin (m + 1), (U i l : ℝ) • b l := by
                funext x
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
                  Int.cast_sum, Int.cast_mul]
                simp_rw [Finset.sum_mul]
                simp_rw [Finset.mul_sum]
                calc ∑ j : Fin (m + 1), ∑ l : Fin (m + 1), ∑ i : Fin (m + 1),
                        (Uinv j i : ℝ) * (U i l : ℝ) * ((c j : ℝ) * b l x)
                    = ∑ j : Fin (m + 1), ∑ i : Fin (m + 1), ∑ l : Fin (m + 1),
                        (Uinv j i : ℝ) * (U i l : ℝ) * ((c j : ℝ) * b l x) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
                        (Uinv j i : ℝ) * (U i l : ℝ) * ((c j : ℝ) * b l x) :=
                      Finset.sum_comm
                  _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
                        (c j : ℝ) * (Uinv j i : ℝ) * ((U i l : ℝ) * b l x) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                        Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by
                refine Finset.sum_congr rfl fun i _ => by rw [Int.cast_sum]
        refine ⟨fun i => d_vec i.succ, ?_⟩
        rw [hv_b', orthProj_sum, Fin.sum_univ_succ, orthProj_smul, hb'_0, orthProj_self hg₀_ne,
          smul_zero, zero_add]
        refine Finset.sum_congr rfl fun i _ => by rw [orthProj_smul]
      -- The span of {orthProj g₀ (v_span k)} has dimension m (= span of p)
      have hspan_p_eq : Submodule.span ℝ (Set.range (fun k : Fin (m + 1) => orthProj g₀ (v_span k))) =
          Submodule.span ℝ (Set.range p) := by
        apply le_antisymm
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨k, rfl⟩
          dsimp only
          obtain ⟨c, hc⟩ := (hv_proj_int k).1
          rw [hc]
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
        · -- Every p i = orthProj g₀ (b' i.succ) is in span {orthProj g₀ (v_span k)} because v_span spans span b = span b'
          have hv_span_b : Submodule.span ℝ (Set.range v_span) = Submodule.span ℝ (Set.range b) := by
            have hle : Submodule.span ℝ (Set.range v_span) ≤ Submodule.span ℝ (Set.range b) := by
              refine Submodule.span_le.mpr ?_
              rintro _ ⟨k, rfl⟩
              obtain ⟨c, hc⟩ := (hv_prop k).1
              rw [hc]
              exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
            exact Submodule.eq_of_le_of_finrank_eq hle
              (by rw [finrank_span_eq_card hv_li, finrank_span_eq_card hli])
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨i, rfl⟩
          have hbi_mem : b' i.succ ∈ Submodule.span ℝ (Set.range v_span) := by
            rw [hv_span_b]
            exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
          refine Submodule.span_induction (p := fun x _ => orthProj g₀ x ∈
              Submodule.span ℝ (Set.range (fun k : Fin (m + 1) => orthProj g₀ (v_span k))))
            (by rintro _ ⟨k, rfl⟩; exact Submodule.subset_span (Set.mem_range_self k))
            (by have : orthProj g₀ (0 : Fin n → ℝ) = 0 := by funext x; simp [orthProj]
                rw [this]; exact Submodule.zero_mem _)
            (fun _ _ _ _ h1 h2 => by rw [orthProj_add]; exact Submodule.add_mem _ h1 h2)
            (fun r _ _ h1 => by rw [orthProj_smul]; exact Submodule.smul_mem _ r h1)
            hbi_mem
      obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent ℝ
        (Set.range (fun k : Fin (m + 1) => orthProj g₀ (v_span k)))
      have hI_fin : Finite I := by
        have hfin_range : (Set.range (fun k : Fin (m + 1) => orthProj g₀ (v_span k))).Finite := Set.finite_range _
        exact (hfin_range.subset hI_sub).to_subtype
      letI : Fintype I := Fintype.ofFinite I
      have hI_card : Nat.card I = m := by
        have h1 := finrank_span_eq_card hI_li
        rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hI_span, hspan_p_eq,
          finrank_span_eq_card hp_li, Fintype.card_fin] at h1
        rw [Nat.card_eq_fintype_card]; exact h1.symm
      let eI : Fin m ≃ I := (Finite.equivFinOfCardEq hI_card).symm
      refine ⟨fun j => (eI j).val, fun j => ?_, hI_li.comp eI eI.injective⟩
      obtain ⟨k, hk⟩ := hI_sub (eI j).property
      dsimp only
      rw [← hk]
      exact hv_proj_int k
    obtain ⟨V, hVdet, hV_norm, hV_prod⟩ := hermite_reduced_basis p hp_li hR hp_span
    let h_vec : Fin m → Fin n → ℝ := fun i => ∑ j, (V i j : ℝ) • p j
    let u_vec : Fin m → Fin n → ℝ := fun i => ∑ j, (V i j : ℝ) • b' j.succ
    let q_int : Fin m → ℤ := fun i => round (dotProduct (u_vec i) g₀ / vecNormSq g₀)
    let W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      Matrix.of fun i j =>
        Fin.cases (if j = 0 then 1 else 0)
          (fun i' => Fin.cases (-q_int i') (fun j' => V i' j') j) i
    have hWdet : |W.det| = 1 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have hrest0 : ∑ j : Fin m, (-1 : ℤ) ^ j.succ.val * W 0 j.succ *
          (W.submatrix Fin.succ j.succ.succAbove).det = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [W]
      rw [hrest0, add_zero]
      have hsub : W.submatrix Fin.succ (0 : Fin (m + 1)).succAbove = V := by
        ext i j; simp [W]
      rw [hsub]
      have hW00 : W 0 0 = 1 := by simp [W]
      rw [hW00]; simpa using hVdet
    let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := W * U
    have hCdet : |C.det| = 1 := by
      dsimp only [C]; rw [Matrix.det_mul, abs_mul, hWdet, hUdet, mul_one]
    have hC_row : ∀ i : Fin (m + 1),
        (∑ j : Fin (m + 1), (C i j : ℝ) • b j) = ∑ k : Fin (m + 1), (W i k : ℝ) • b' k := by
      intro i
      dsimp only [C, b']
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Int.cast_sum,
        Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    have hC0 : (∑ j : Fin (m + 1), (C 0 j : ℝ) • b j) = g₀ := by
      rw [hC_row 0, Fin.sum_univ_succ]
      have hrest0 : ∑ k : Fin m, (W 0 k.succ : ℝ) • b' k.succ = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [W]
      rw [hrest0, add_zero]; simp [W, hb'_0]
    have hCs : ∀ i : Fin m,
        (∑ j : Fin (m + 1), (C i.succ j : ℝ) • b j) =
          h_vec i + (dotProduct (u_vec i) g₀ / vecNormSq g₀ - (q_int i : ℝ)) • g₀ := by
      intro i
      rw [hC_row i.succ, Fin.sum_univ_succ]
      have h1 : (W i.succ 0 : ℝ) = -(q_int i : ℝ) := by simp [W]
      have h2 : ∑ k : Fin m, (W i.succ k.succ : ℝ) • b' k.succ = u_vec i := by
        dsimp only [u_vec]; refine Finset.sum_congr rfl fun k _ => by simp [W]
      rw [h1, h2, hb'_0]
      have hh_eq : h_vec i = orthProj g₀ (u_vec i) := by
        dsimp only [h_vec, u_vec, p]
        rw [orthProj_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [orthProj_smul]
      rw [hh_eq]
      funext x
      simp only [orthProj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hCs_norm : ∀ i : Fin m,
        vecNorm (∑ j : Fin (m + 1), (C i.succ j : ℝ) • b j) ≤ 2 * vecNorm (h_vec i) := by
      intro i
      set g_i := ∑ j : Fin (m + 1), (C i.succ j : ℝ) • b j
      set t_i : ℝ := dotProduct (u_vec i) g₀ / vecNormSq g₀ - (q_int i : ℝ)
      have ht_abs : |t_i| ≤ 1 / 2 := abs_sub_round _
      have ht_sq : t_i ^ 2 ≤ 1 / 4 := by
        have h1 : |t_i| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht_abs 2
        rw [sq_abs] at h1; linarith
      have horth : dotProduct (h_vec i) (t_i • g₀) = 0 := by
        rw [dotProduct_smul, smul_eq_mul]
        have hd : dotProduct (h_vec i) g₀ = 0 := by
          dsimp only [h_vec, p]
          rw [sum_dotProduct]
          exact Finset.sum_eq_zero fun j _ => by
            rw [smul_dotProduct, smul_eq_mul, orthProj_dot hg₀_ne, mul_zero]
        rw [hd, mul_zero]
      have hpyth : vecNormSq g_i = vecNormSq (h_vec i) + t_i ^ 2 * vecNormSq g₀ := by
        have h1 := vecNormSq_add_orth (h_vec i) (t_i • g₀) horth
        rw [← hCs i] at h1
        rw [h1, vecNormSq_smul]
      have hCi_ne : C i.succ ≠ 0 := by
        intro h0
        have hdet0 : C.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i.succ (fun j => congrFun h0 j)
        rw [hdet0, abs_zero] at hCdet; norm_num at hCdet
      have hge_g0 : vecNormSq g₀ ≤ vecNormSq g_i := by
        have h1 := hc₀_min (C i.succ) hCi_ne
        have h2 : vecNorm g₀ ^ 2 ≤ vecNorm g_i ^ 2 := pow_le_pow_left₀ (vecNorm_nonneg _) h1 2
        rwa [vecNorm_sq, vecNorm_sq] at h2
      have h34 : (3 / 4 : ℝ) * vecNormSq g₀ ≤ vecNormSq (h_vec i) := by
        have hnn := vecNormSq_nonneg g₀
        nlinarith [hpyth, ht_sq, hge_g0]
      have hle4 : vecNormSq g_i ≤ 4 * vecNormSq (h_vec i) := by
        have hnn := vecNormSq_nonneg g₀
        nlinarith [hpyth, ht_sq, h34]
      have hsq : vecNorm g_i ^ 2 ≤ (2 * vecNorm (h_vec i)) ^ 2 := by
        rw [vecNorm_sq, mul_pow, vecNorm_sq]; linarith
      exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (vecNorm_nonneg _))
    refine ⟨C, hCdet, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [hC0]
        exact le_trans hg₀_le_R (le_mul_of_one_le_left hR (one_le_pow₀ (by norm_num)))
      | succ i' =>
        calc vecNorm (∑ j, (C i'.succ j : ℝ) • b j)
            ≤ 2 * vecNorm (h_vec i') := hCs_norm i'
          _ ≤ 2 * ((2 : ℝ) ^ m * R) := mul_le_mul_of_nonneg_left (hV_norm i') (by norm_num)
          _ = (2 : ℝ) ^ (m + 1) * R := by rw [pow_succ]; ring
    · rw [Fin.prod_univ_succ, hC0]
      have hprod_s : ∏ i : Fin m, vecNorm (∑ j, (C i.succ j : ℝ) • b j) ≤
          (2 : ℝ) ^ m * ∏ i : Fin m, vecNorm (h_vec i) := by
        calc ∏ i : Fin m, vecNorm (∑ j, (C i.succ j : ℝ) • b j)
            ≤ ∏ i : Fin m, (2 * vecNorm (h_vec i)) :=
              finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => vecNorm_nonneg _)
                (fun i _ => hCs_norm i)
          _ = (2 : ℝ) ^ m * ∏ i : Fin m, vecNorm (h_vec i) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hexp : m + m * (m - 1) / 2 = (m + 1) * m / 2 := by
        rcases m with _ | k
        · rfl
        · simp only [Nat.add_sub_cancel]
          have h1 : (k + 1) * k = 2 * ((k + 1) * k / 2) :=
            (Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd).symm
          have h2 : (k + 2) * (k + 1) = 2 * ((k + 2) * (k + 1) / 2) :=
            (Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 2)).two_dvd).symm
          have h3 : (k + 2) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by ring
          have h4 : 2 * (k + 1 + (k + 1) * k / 2) = 2 * ((k + 2) * (k + 1) / 2) := by linarith
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h4
      have hsqrt_gd : vecNorm g₀ * Real.sqrt (gramDet p) = Real.sqrt (gramDet b) := by
        rw [hp_gd, Real.sqrt_mul (vecNormSq_nonneg g₀)]; rfl
      calc vecNorm g₀ * ∏ i : Fin m, vecNorm (∑ j, (C i.succ j : ℝ) • b j)
          ≤ vecNorm g₀ * ((2 : ℝ) ^ m * ∏ i : Fin m, vecNorm (h_vec i)) :=
            mul_le_mul_of_nonneg_left hprod_s (vecNorm_nonneg g₀)
        _ ≤ vecNorm g₀ * ((2 : ℝ) ^ m * ((2 : ℝ) ^ (m * (m - 1) / 2) * Real.sqrt (gramDet p))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV_prod (by positivity)) (vecNorm_nonneg g₀)
        _ = (2 : ℝ) ^ (m + m * (m - 1) / 2) * (vecNorm g₀ * Real.sqrt (gramDet p)) := by
            rw [pow_add]; ring
        _ = (2 : ℝ) ^ ((m + 1) * m / 2) * Real.sqrt (gramDet b) := by
            rw [hexp, hsqrt_gd]

lemma hermite_cramer_bound {m n : ℕ} {g : Fin m → Fin n → ℝ} (hli : LinearIndependent ℝ g)
    {H : ℝ} (hH : ∏ i : Fin m, vecNorm (g i) ≤ H * Real.sqrt (gramDet g))
    (z : Fin m → ℝ) (i : Fin m) :
    |z i| ≤ H * vecNorm (∑ j : Fin m, z j • g j) / vecNorm (g i) := by
  have hgi_pos : 0 < vecNorm (g i) := (vecNorm_pos_iff _).mpr (hli.ne_zero i)
  have hgd_pos : 0 < Real.sqrt (gramDet g) := Real.sqrt_pos.mpr (gramDet_pos_of_linearIndependent hli)
  have hcr := gramDet_cramer_coord hli z i
  rw [le_div_iff₀ hgi_pos]
  have hmul : |z i| * vecNorm (g i) * Real.sqrt (gramDet g) ≤
      H * vecNorm (∑ j : Fin m, z j • g j) * Real.sqrt (gramDet g) := by
    calc |z i| * vecNorm (g i) * Real.sqrt (gramDet g)
        = (|z i| * Real.sqrt (gramDet g)) * vecNorm (g i) := by ring
      _ ≤ (vecNorm (∑ j : Fin m, z j • g j) * ∏ j ∈ Finset.univ.erase i, vecNorm (g j)) * vecNorm (g i) :=
          mul_le_mul_of_nonneg_right hcr hgi_pos.le
      _ = vecNorm (∑ j : Fin m, z j • g j) * (vecNorm (g i) * ∏ j ∈ Finset.univ.erase i, vecNorm (g j)) := by ring
      _ = vecNorm (∑ j : Fin m, z j • g j) * ∏ j : Fin m, vecNorm (g j) := by
          rw [Finset.mul_prod_erase Finset.univ (fun j => vecNorm (g j)) (Finset.mem_univ i)]
      _ ≤ vecNorm (∑ j : Fin m, z j • g j) * (H * Real.sqrt (gramDet g)) :=
          mul_le_mul_of_nonneg_left hH (vecNorm_nonneg _)
      _ = H * vecNorm (∑ j : Fin m, z j • g j) * Real.sqrt (gramDet g) := by ring
  exact le_of_mul_le_mul_right hmul hgd_pos


/- ============================================================
   Part 3: Ruzsa Modeling, Bogolyubov, Proper Bohr GAP & Covering
   ============================================================ -/

def centeredRep (p : ℕ) (x : ZMod p) : ℤ :=
  if 2 * x.val ≤ p then (x.val : ℤ) else (x.val : ℤ) - (p : ℤ)

lemma centeredRep_cast (p : ℕ) [NeZero p] (x : ZMod p) :
    (centeredRep p x : ZMod p) = x := by
  unfold centeredRep
  split_ifs
  · rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val x
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self, sub_zero]

lemma centeredRep_abs_le (p : ℕ) [NeZero p] (x : ZMod p) :
    2 * |centeredRep p x| ≤ (p : ℤ) := by
  have hlt : x.val < p := x.val_lt
  unfold centeredRep
  split_ifs with h
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega
  · rw [abs_of_neg (by omega)]; omega

lemma centeredRep_of_int {p : ℕ} [NeZero p] {z : ℤ} (hz : 2 * |z| < (p : ℤ)) :
    centeredRep p (z : ZMod p) = z := by
  have hp_pos : 0 < p := NeZero.pos p
  have hcast : ((centeredRep p (z : ZMod p) - z : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, centeredRep_cast, sub_self]
  have hdvd : (p : ℤ) ∣ centeredRep p (z : ZMod p) - z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
  have h1 := centeredRep_abs_le p (z : ZMod p)
  have habs : |centeredRep p (z : ZMod p) - z| < (p : ℤ) := by
    have htri : |centeredRep p (z : ZMod p) - z| ≤ |centeredRep p (z : ZMod p)| + |z| := abs_sub _ _
    linarith
  by_contra hne
  have hsub_ne : centeredRep p (z : ZMod p) - z ≠ 0 := sub_ne_zero.mpr hne
  have hdvd_abs : (p : ℤ) ∣ |centeredRep p (z : ZMod p) - z| := by
    rcases le_or_gt 0 (centeredRep p (z : ZMod p) - z) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
  have hge := Int.le_of_dvd (abs_pos.mpr hsub_ne) hdvd_abs
  linarith

lemma centeredRep_zero (p : ℕ) [NeZero p] : centeredRep p 0 = 0 := by
  unfold centeredRep; simp

lemma centeredRep_ne_zero_iff {p : ℕ} [NeZero p] {x : ZMod p} :
    centeredRep p x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h hx; rw [hx, centeredRep_zero] at h; exact h rfl
  · intro h h0; apply h; rw [← centeredRep_cast p x, h0, Int.cast_zero]

lemma centeredRep_inj (p : ℕ) [NeZero p] : Function.Injective (centeredRep p) := by
  intro x y h
  rw [← centeredRep_cast p x, ← centeredRep_cast p y, h]

open scoped Pointwise in
lemma pluennecke_nsmul_sub_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : ((A + A).card : ℝ) ≤ K * (A.card : ℝ))
    (m n : ℕ) :
    (((m • A - n • A).card : ℝ)) ≤ K ^ (m + n) * (A.card : ℝ) := by
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A m n
  have hpr_r : ((m • A - n • A).card : ℝ) ≤
      (((A + A).card : ℝ) / (A.card : ℝ)) ^ (m + n) * (A.card : ℝ) := by
    have hq : (((m • A - n • A).card : ℚ) : ℝ) ≤
        ((((((A + A).card : ℚ) / (A.card : ℚ)) ^ (m + n) * (A.card : ℚ)) : ℚ) : ℝ) := by
      exact_mod_cast hpr
    simpa using hq
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hdiv : ((A + A).card : ℝ) / (A.card : ℝ) ≤ K := (div_le_iff₀ hA_pos).mpr hK
  exact le_trans hpr_r (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hdiv (m + n)) hA_pos.le)

open scoped Pointwise in
lemma ruzsa_modeling {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (hA : A.Nonempty)
    {K : ℝ} (hK1 : 1 ≤ K) (hK : ((A + A).card : ℝ) ≤ K * (A.card : ℝ))
    (hp_big : 100 * K ^ 16 * (A.card : ℝ) + 100 < (p : ℝ)) :
    ∃ (q : ℕ) (_ : Fact q.Prime) (a₀ : ZMod p) (A₁ : Finset (ZMod p)) (lam : ZMod p),
      lam ≠ 0 ∧ a₀ ∈ A₁ ∧ A₁ ⊆ A ∧
      A.card ≤ 32 * A₁.card ∧
      A.card ≤ q ∧
      (q : ℝ) ≤ 4 * K ^ 16 * (A.card : ℝ) + 8 ∧
      q < p ∧
      (∀ x ∈ A₁.image (· - a₀), 32 * |centeredRep p (lam * x)| < (p : ℤ)) ∧
      (∀ z ∈ 8 • A - 8 • A, z ≠ 0 → ¬ ((q : ℤ) ∣ centeredRep p (lam * z))) := by
  classical
  have hp_prime : p.Prime := Fact.out
  set D := 8 • A - 8 • A
  have hD_card : (D.card : ℝ) ≤ K ^ 16 * (A.card : ℝ) := by
    simpa [D] using pluennecke_nsmul_sub_bound hA hK 8 8
  set M_q : ℕ := max 2 (2 * D.card + 1)
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul M_q (by omega)
  haveI : Fact q.Prime := ⟨hq_prime⟩
  have hq_gt_2D : 2 * D.card + 1 < q := lt_of_le_of_lt (le_max_right _ _) hq_gt
  have hq_le_r : (q : ℝ) ≤ 4 * K ^ 16 * (A.card : ℝ) + 8 := by
    have h1 : q ≤ 4 * D.card + 6 := by dsimp only [M_q] at hq_le; omega
    have h1r : (q : ℝ) ≤ 4 * (D.card : ℝ) + 6 := by exact_mod_cast h1
    linarith
  have hq_lt_p : q < p := by
    have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
    have hK16 : (1 : ℝ) ≤ K ^ 16 := one_le_pow₀ hK1
    have : (q : ℝ) < (p : ℝ) := by nlinarith
    exact_mod_cast this
  -- Count bad lam in (Finset.univ : Finset (ZMod p)).erase 0
  let UnitsP := (Finset.univ : Finset (ZMod p)).erase 0
  let Bad := (D.erase 0).biUnion fun z =>
    UnitsP.filter fun lam => (q : ℤ) ∣ centeredRep p (lam * z)
  have hbad_single : ∀ z ∈ D.erase 0,
      (UnitsP.filter fun lam => (q : ℤ) ∣ centeredRep p (lam * z)).card * q ≤ p := by
    intro z hz
    have hz_ne : z ≠ 0 := (Finset.mem_erase.mp hz).1
    -- Map lam |-> centeredRep p (lam * z) / q into Icc (-(p/(2q))) (p/(2q)) \ {0}
    set K_bd : ℕ := p / (2 * q)
    let Targets := (Finset.Icc (-(K_bd : ℤ)) (K_bd : ℤ)).erase 0
    have hcard_T : Targets.card ≤ 2 * K_bd := by
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(K_bd : ℤ)) (K_bd : ℤ) := by simp
      rw [Finset.card_erase_of_mem h0mem, Int.card_Icc]
      omega
    have hinj : (UnitsP.filter fun lam => (q : ℤ) ∣ centeredRep p (lam * z)).card ≤ Targets.card := by
      refine Finset.card_le_card_of_injOn (fun lam => centeredRep p (lam * z) / (q : ℤ)) ?_ ?_
      · intro lam hlam
        have ⟨hlam_u, hdvd⟩ := Finset.mem_filter.mp hlam
        have hlam_ne : lam ≠ 0 := (Finset.mem_erase.mp hlam_u).1
        have hmul_ne : lam * z ≠ 0 := mul_ne_zero hlam_ne hz_ne
        have hcr_ne : centeredRep p (lam * z) ≠ 0 := centeredRep_ne_zero_iff.mpr hmul_ne
        have hcr_abs := centeredRep_abs_le p (lam * z)
        obtain ⟨k, hk⟩ := hdvd
        have hdiv : centeredRep p (lam * z) / (q : ℤ) = k := by
          rw [hk, mul_comm, Int.mul_ediv_cancel _ (by exact_mod_cast hq_prime.ne_zero)]
        dsimp only
        rw [hdiv]
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Icc.mpr ?_⟩
        · intro hk0; rw [hk0, mul_zero] at hk; exact hcr_ne hk
        · have hk_abs : 2 * (q : ℤ) * |k| ≤ (p : ℤ) := by
            rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)] at hcr_abs; linarith
          have hk_le : |k| ≤ (K_bd : ℤ) := by
            have h1 : k.natAbs * (2 * q) ≤ p := by
              have : (2 * q : ℤ) * (k.natAbs : ℤ) ≤ (p : ℤ) := by
                rwa [Int.abs_eq_natAbs] at hk_abs
              have h2 : 2 * q * k.natAbs ≤ p := by exact_mod_cast this
              linarith
            have h2 : k.natAbs ≤ p / (2 * q) := Nat.le_div_iff_mul_le (by have := hq_prime.pos; omega) |>.mpr h1
            rw [Int.abs_eq_natAbs]; exact_mod_cast h2
          exact abs_le.mp hk_le
      · intro l₁ hl₁ l₂ hl₂ heq
        have hd1 := (Finset.mem_filter.mp hl₁).2
        have hd2 := (Finset.mem_filter.mp hl₂).2
        have hcr_eq : centeredRep p (l₁ * z) = centeredRep p (l₂ * z) := by
          dsimp only at heq
          rw [← Int.mul_ediv_cancel' hd1, ← Int.mul_ediv_cancel' hd2, heq]
        exact mul_right_cancel₀ hz_ne (centeredRep_inj p hcr_eq)
    have hmul_le : 2 * K_bd * q ≤ p := by
      have := Nat.div_mul_le_self p (2 * q)
      dsimp only [K_bd]; linarith
    exact le_trans (Nat.mul_le_mul_right q (le_trans hinj hcard_T)) hmul_le
  have hBad_lt : Bad.card < UnitsP.card := by
    have h1 : Bad.card * q ≤ (D.erase 0).card * p := by
      calc Bad.card * q
          ≤ (∑ z ∈ D.erase 0, (UnitsP.filter fun lam => (q : ℤ) ∣ centeredRep p (lam * z)).card) * q :=
            Nat.mul_le_mul_right q Finset.card_biUnion_le
        _ = ∑ z ∈ D.erase 0, ((UnitsP.filter fun lam => (q : ℤ) ∣ centeredRep p (lam * z)).card * q) := by
            rw [Finset.sum_mul]
        _ ≤ ∑ _z ∈ D.erase 0, p := Finset.sum_le_sum hbad_single
        _ = (D.erase 0).card * p := by simp
    have hU_card : UnitsP.card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have hDe_le : (D.erase 0).card ≤ D.card := Finset.card_erase_le
    rw [hU_card]
    by_contra hge
    push Not at hge
    have h2 : (p - 1) * q ≤ D.card * p := le_trans (Nat.mul_le_mul_right q hge) (le_trans h1 (Nat.mul_le_mul_right p hDe_le))
    -- Since q >= 2 * D.card + 2 and p >= 3, (p - 1) * q >= (p - 1) * (2 * D.card + 2) > D.card * p
    have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
    have hK16 : (1 : ℝ) ≤ K ^ 16 := one_le_pow₀ hK1
    have hp3 : 3 ≤ p := by
      have : (3 : ℝ) ≤ (p : ℝ) := by nlinarith
      exact_mod_cast this
    have hq_ge : 2 * D.card + 2 ≤ q := by omega
    have hmul_ge : (p - 1) * (2 * D.card + 2) ≤ D.card * p :=
      le_trans (Nat.mul_le_mul_left _ hq_ge) h2
    have hmul_z : ((p : ℤ) - 1) * (2 * (D.card : ℤ) + 2) ≤ (D.card : ℤ) * (p : ℤ) := by
      have hp1 : 1 ≤ p := by omega
      have hcast : ((p - 1 : ℕ) : ℤ) * (2 * (D.card : ℤ) + 2) ≤ (D.card : ℤ) * (p : ℤ) := by
        exact_mod_cast hmul_ge
      rwa [Nat.cast_sub hp1, Nat.cast_one] at hcast
    have hp3z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
    have hDz : (0 : ℤ) ≤ (D.card : ℤ) := Nat.cast_nonneg _
    nlinarith
  have hgood_ne : (UnitsP \ Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h0)
    omega
  obtain ⟨lam, hlam_mem⟩ := hgood_ne
  have hlam_u : lam ∈ UnitsP := (Finset.mem_sdiff.mp hlam_mem).1
  have hlam_nb : lam ∉ Bad := (Finset.mem_sdiff.mp hlam_mem).2
  have hlam_ne : lam ≠ 0 := (Finset.mem_erase.mp hlam_u).1
  have hlam_good : ∀ z ∈ D, z ≠ 0 → ¬ ((q : ℤ) ∣ centeredRep p (lam * z)) := by
    intro z hz hzne hdvd
    apply hlam_nb
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr ⟨hzne, hz⟩,
      Finset.mem_filter.mpr ⟨hlam_u, hdvd⟩⟩
  -- Pigeonhole A into 32 buckets according to (32 * (lam * a).val) / p
  let bucket : ℕ → Finset (ZMod p) := fun j => A.filter fun a => (32 * (lam * a).val) / p = j
  have hsum_buckets : ∑ j ∈ Finset.range 32, (bucket j).card = A.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_range, bucket, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, ha, _⟩; exact ha
      · intro ha
        refine ⟨(32 * (lam * a).val) / p, ?_, ha, rfl⟩
        exact Nat.div_lt_of_lt_mul (by have := (lam * a).val_lt; omega)
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hex_j : ∃ j₀ ∈ Finset.range 32, A.card ≤ 32 * (bucket j₀).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ j ∈ Finset.range 32, 32 * (bucket j).card < ∑ _j ∈ Finset.range 32, A.card :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by decide)) fun j hj => hall j hj
    rw [← Finset.mul_sum, hsum_buckets] at hlt
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
    omega
  obtain ⟨j₀, _, hj₀_card⟩ := hex_j
  set A₁ := bucket j₀
  have hA₁_ne : A₁.Nonempty := Finset.card_pos.mp (by have := hA.card_pos; omega)
  obtain ⟨a₀, ha₀⟩ := hA₁_ne
  have hA_le_q : A.card ≤ q := by
    have h1 : A.card ≤ D.card := by
      refine Finset.card_le_card_of_injOn (fun a => a - a₀) ?_ (fun x _ y _ h => sub_left_injective h)
      intro a ha
      have h81 : a + 7 • a₀ ∈ 8 • A := by
        rw [show (8 : ℕ) = 1 + 7 by rfl, add_nsmul, one_nsmul]
        exact Finset.add_mem_add ha (Finset.nsmul_mem_nsmul (Finset.filter_subset _ _ ha₀))
      have h82 : 8 • a₀ ∈ 8 • A := Finset.nsmul_mem_nsmul (Finset.filter_subset _ _ ha₀)
      have hsub := Finset.sub_mem_sub h81 h82
      have heq : a + 7 • a₀ - 8 • a₀ = a - a₀ := by
        rw [show (8 : ℕ) = 7 + 1 by rfl, add_nsmul, one_nsmul]; abel
      rwa [heq] at hsub
    omega
  refine ⟨q, inferInstance, a₀, A₁, lam, hlam_ne, ha₀, Finset.filter_subset _ _,
    hj₀_card, hA_le_q, hq_le_r, hq_lt_p, ?_, hlam_good⟩
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  have hba : (32 * (lam * a).val) / p = j₀ := (Finset.mem_filter.mp ha).2
  have hba0 : (32 * (lam * a₀).val) / p = j₀ := (Finset.mem_filter.mp ha₀).2
  have hdiff_lt : |((lam * a).val : ℤ) - ((lam * a₀).val : ℤ)| * 32 < (p : ℤ) := by
    have h1 := Nat.div_mul_le_self (32 * (lam * a).val) p
    have h2 := Nat.lt_div_mul_add (a := 32 * (lam * a).val) (b := p) hp_prime.pos
    have h3 := Nat.div_mul_le_self (32 * (lam * a₀).val) p
    have h4 := Nat.lt_div_mul_add (a := 32 * (lam * a₀).val) (b := p) hp_prime.pos
    rw [hba] at h1 h2; rw [hba0] at h3 h4
    have h1z : (j₀ : ℤ) * (p : ℤ) ≤ 32 * ((lam * a).val : ℤ) := by exact_mod_cast h1
    have h2z : 32 * ((lam * a).val : ℤ) < (j₀ : ℤ) * (p : ℤ) + (p : ℤ) := by exact_mod_cast h2
    have h3z : (j₀ : ℤ) * (p : ℤ) ≤ 32 * ((lam * a₀).val : ℤ) := by exact_mod_cast h3
    have h4z : 32 * ((lam * a₀).val : ℤ) < (j₀ : ℤ) * (p : ℤ) + (p : ℤ) := by exact_mod_cast h4
    have hab : -((p : ℤ)) < 32 * (((lam * a).val : ℤ) - ((lam * a₀).val : ℤ)) ∧
        32 * (((lam * a).val : ℤ) - ((lam * a₀).val : ℤ)) < (p : ℤ) := by constructor <;> linarith
    have hmul_abs : |((lam * a).val : ℤ) - ((lam * a₀).val : ℤ)| * 32 =
        |32 * (((lam * a).val : ℤ) - ((lam * a₀).val : ℤ))| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 32), mul_comm]
    rw [hmul_abs, abs_lt]
    exact hab
  set d_int : ℤ := ((lam * a).val : ℤ) - ((lam * a₀).val : ℤ)
  have hd_cast : (d_int : ZMod p) = lam * (a - a₀) := by
    dsimp only [d_int]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      mul_sub]
  have hd_small : 2 * |d_int| < (p : ℤ) := by
    have : 0 ≤ |d_int| := abs_nonneg _
    linarith
  rw [← hd_cast, centeredRep_of_int hd_small]
  linarith

lemma zmod_parseval {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ ξ : ZMod q, ‖ZMod.dft f ξ‖ ^ 2 = (q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2 := by
  have hconj : ∀ x : ZMod q, star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := fun x => by
    calc star (ZMod.stdAddChar x)
        = (((ZMod.toCircle x)⁻¹ : Circle) : ℂ) := (Circle.coe_inv_eq_conj (ZMod.toCircle x)).symm
      _ = ZMod.stdAddChar (-x) := by
          rw [ZMod.stdAddChar_apply, (ZMod.toCircle (N := q)).map_neg_eq_inv]
  have hinv : ∀ x : ZMod q, ∑ ξ : ZMod q, ZMod.stdAddChar (x * ξ) * ZMod.dft f ξ = (q : ℂ) * f x := by
    intro x
    have hv := congrFun (ZMod.dft_dft f) (-x)
    simpa only [ZMod.dft_apply (ZMod.dft f), smul_eq_mul, mul_neg, neg_neg, mul_comm _ x] using hv
  have hmain : ∑ ξ : ZMod q, ZMod.dft f ξ * star (ZMod.dft f ξ) =
      (q : ℂ) * ∑ x : ZMod q, f x * star (f x) := by
    calc ∑ ξ : ZMod q, ZMod.dft f ξ * star (ZMod.dft f ξ)
        = ∑ ξ : ZMod q, ∑ x : ZMod q, (ZMod.stdAddChar (x * ξ) * ZMod.dft f ξ) * star (f x) := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          have hexp : star (ZMod.dft f ξ) = ∑ x : ZMod q, ZMod.stdAddChar (x * ξ) * star (f x) := by
            rw [ZMod.dft_apply]
            simp only [smul_eq_mul, star_sum, star_mul', hconj, neg_neg]
          rw [hexp, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x : ZMod q, ((q : ℂ) * f x) * star (f x) := by
          rw [Finset.sum_comm]
          simp only [← Finset.sum_mul, hinv]
      _ = (q : ℂ) * ∑ x : ZMod q, f x * star (f x) := by simp only [mul_assoc, Finset.mul_sum]
  have hnorm : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj z
  simp only [hnorm] at hmain
  exact_mod_cast hmain

lemma stdAddChar_re_eq_cos {q : ℕ} [NeZero q] (y : ZMod q) :
    (ZMod.stdAddChar y).re = Real.cos (2 * Real.pi * (y.val : ℝ) / (q : ℝ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have heq : (2 * ↑Real.pi * Complex.I * ↑y.val / ↑q : ℂ) =
      ((2 * Real.pi * (y.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I_re]

lemma cos_pos_of_distInt_lt_quarter {x : ℝ} (hx : Audit.A2790.distInt x < 1 / 4) :
    0 < Real.cos (2 * Real.pi * x) := by
  set k : ℤ := round x
  have hper : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * (x - (k : ℝ))) := by
    have heq : 2 * Real.pi * x = 2 * Real.pi * (x - (k : ℝ)) + (k : ℤ) * (2 * Real.pi) := by ring
    rw [heq, Real.cos_add_int_mul_two_pi]
  rw [hper]
  have habs : |x - (k : ℝ)| < 1 / 4 := hx
  rw [abs_lt] at habs
  have hpi : 0 < Real.pi := Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩

lemma four_sum_mul_expand {α : Type*} (s : Finset α) (f g : α → ℂ) (c : ℂ) :
    (∑ a ∈ s, f a) * (∑ a ∈ s, f a) * (∑ a ∈ s, g a) * (∑ a ∈ s, g a) * c =
      ∑ a₁ ∈ s, ∑ a₂ ∈ s, ∑ a₃ ∈ s, ∑ a₄ ∈ s, f a₁ * f a₂ * g a₃ * g a₄ * c := by
  have h1 : (∑ a ∈ s, f a) * (∑ a ∈ s, f a) = ∑ a₁ ∈ s, ∑ a₂ ∈ s, f a₁ * f a₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.mul_sum s f (f a₁)
  have h2 : (∑ a₁ ∈ s, ∑ a₂ ∈ s, f a₁ * f a₂) * (∑ a₃ ∈ s, g a₃) =
      ∑ a₁ ∈ s, ∑ a₂ ∈ s, ∑ a₃ ∈ s, f a₁ * f a₂ * g a₃ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₂ _ => Finset.mul_sum s g (f a₁ * f a₂)
  have h3 : (∑ a₁ ∈ s, ∑ a₂ ∈ s, ∑ a₃ ∈ s, f a₁ * f a₂ * g a₃) * (∑ a₄ ∈ s, g a₄) =
      ∑ a₁ ∈ s, ∑ a₂ ∈ s, ∑ a₃ ∈ s, ∑ a₄ ∈ s, f a₁ * f a₂ * g a₃ * g a₄ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₃ _ => Finset.mul_sum s g (f a₁ * f a₂ * g a₃)
  rw [h1, h2, h3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₃ _ => Finset.sum_mul s _ c

open scoped Pointwise in
lemma bogolyubov_zmod {q : ℕ} [Fact q.Prime] {A' : Finset (ZMod q)} (hA' : A'.Nonempty) :
    let f : ZMod q → ℂ := fun x => if x ∈ A' then 1 else 0
    let S : Finset (ZMod q) := (Finset.univ.erase 0).filter
      (fun ξ => (A'.card : ℝ) ^ 3 / (2 * (q : ℝ)) ≤ ‖ZMod.dft f ξ‖ ^ 2)
    (S.card : ℝ) ≤ 2 * ((q : ℝ) / (A'.card : ℝ)) ^ 2 ∧
    ∀ x : ZMod q, (∀ ξ ∈ S, Audit.A2790.distInt (((x * ξ).val : ℝ) / (q : ℝ)) < 1 / 4) →
      x ∈ 2 • A' - 2 • A' := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have hA_pos : (0 : ℝ) < (A'.card : ℝ) := by exact_mod_cast hA'.card_pos
  let f : ZMod q → ℂ := fun x => if x ∈ A' then 1 else 0
  let F : ZMod q → ℂ := ZMod.dft f
  let S : Finset (ZMod q) := (Finset.univ.erase 0).filter
    (fun ξ => (A'.card : ℝ) ^ 3 / (2 * (q : ℝ)) ≤ ‖F ξ‖ ^ 2)
  have hpars : ∑ ξ : ZMod q, ‖F ξ‖ ^ 2 = (q : ℝ) * (A'.card : ℝ) := by
    have h1 := zmod_parseval f
    have h2 : ∑ x : ZMod q, ‖f x‖ ^ 2 = (A'.card : ℝ) := by
      have ht : ∀ x : ZMod q, ‖f x‖ ^ 2 = if x ∈ A' then (1 : ℝ) else 0 := fun x => by
        by_cases hx : x ∈ A' <;> simp [f, hx]
      simp [ht]
    rwa [h2] at h1
  have hF0 : F 0 = (A'.card : ℂ) := by
    dsimp only [F]
    rw [ZMod.dft_apply_zero]
    simp [f]
  constructor
  · -- Bound S.card <= 2 * (q / |A'|)^2
    have hsum_S : (S.card : ℝ) * ((A'.card : ℝ) ^ 3 / (2 * (q : ℝ))) ≤ (q : ℝ) * (A'.card : ℝ) := by
      calc (S.card : ℝ) * ((A'.card : ℝ) ^ 3 / (2 * (q : ℝ)))
          = ∑ _ξ ∈ S, ((A'.card : ℝ) ^ 3 / (2 * (q : ℝ))) := by simp
        _ ≤ ∑ ξ ∈ S, ‖F ξ‖ ^ 2 := Finset.sum_le_sum fun ξ hξ => (Finset.mem_filter.mp hξ).2
        _ ≤ ∑ ξ : ZMod q, ‖F ξ‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
        _ = (q : ℝ) * (A'.card : ℝ) := hpars
    rw [div_pow]
    have hden : 0 < (A'.card : ℝ) ^ 3 / (2 * (q : ℝ)) := by positivity
    have hdiv := (le_div_iff₀ hden).mpr hsum_S
    have hrhs : (q : ℝ) * (A'.card : ℝ) / ((A'.card : ℝ) ^ 3 / (2 * (q : ℝ))) =
        2 * ((q : ℝ) ^ 2 / (A'.card : ℝ) ^ 2) := by
      field_simp [hq_pos.ne', hA_pos.ne']
    linarith
  · -- Representation count > 0 => x ∈ 2 • A' - 2 • A'
    intro x hxS
    -- Show ∑ ξ, (F ξ * star (F ξ)) ^ 2 * stdAddChar (x * ξ) = q * #{(a1,a2,a3,a4) ∈ A'^4 | a1+a2-a3-a4 = x}
    let Q4 := (A' ×ˢ A' ×ˢ A' ×ˢ A').filter (fun t => t.1 + t.2.1 - t.2.2.1 - t.2.2.2 = x)
    have hchar_orth : ∀ y : ZMod q, ∑ ξ : ZMod q, ZMod.stdAddChar (y * ξ) = if y = 0 then (q : ℂ) else 0 := by
      intro y
      have h1 := congrFun (ZMod.dft_dft (fun z : ZMod q => if z = (0 : ZMod q) then (1 : ℂ) else 0)) (-y)
      have h_inner : ZMod.dft (fun z : ZMod q => if z = (0 : ZMod q) then (1 : ℂ) else 0) = fun _ => (1 : ℂ) := by
        funext ξ; rw [ZMod.dft_apply]; simp
      rw [h_inner, ZMod.dft_apply] at h1
      simp only [smul_eq_mul, mul_one, neg_neg, mul_neg, mul_comm _ y] at h1
      simpa [neg_eq_zero] using h1
    have hconj : ∀ y : ZMod q, star (ZMod.stdAddChar y) = ZMod.stdAddChar (-y) := fun y => by
      calc star (ZMod.stdAddChar y)
          = (((ZMod.toCircle y)⁻¹ : Circle) : ℂ) := (Circle.coe_inv_eq_conj (ZMod.toCircle y)).symm
        _ = ZMod.stdAddChar (-y) := by
            rw [ZMod.stdAddChar_apply, (ZMod.toCircle (N := q)).map_neg_eq_inv]
    have hfour_eq : ∑ ξ : ZMod q, ((‖F ξ‖ ^ 4 : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ) = (q : ℂ) * (Q4.card : ℂ) := by
      have hterm : ∀ ξ : ZMod q, ((‖F ξ‖ ^ 4 : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ) =
          ∑ a₁ ∈ A', ∑ a₂ ∈ A', ∑ a₃ ∈ A', ∑ a₄ ∈ A',
            ZMod.stdAddChar ((x - a₁ - a₂ + a₃ + a₄) * ξ) := by
        intro ξ
        have hF_sum : F ξ = ∑ a ∈ A', ZMod.stdAddChar (-(a * ξ)) := by
          dsimp only [F]; rw [ZMod.dft_apply]
          have hflt : Finset.univ.filter (fun a => a ∈ A') = A' := by ext a; simp
          simp only [f, smul_eq_mul, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hflt]
        have hFs_sum : star (F ξ) = ∑ a ∈ A', ZMod.stdAddChar (a * ξ) := by
          rw [hF_sum, star_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [hconj, neg_neg]
        have hnorm4 : ((‖F ξ‖ ^ 4 : ℝ) : ℂ) = F ξ * F ξ * star (F ξ) * star (F ξ) := by
          have h2 : F ξ * star (F ξ) = ((‖F ξ‖ ^ 2 : ℝ) : ℂ) := by
            simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (F ξ)
          calc ((‖F ξ‖ ^ 4 : ℝ) : ℂ)
              = ((‖F ξ‖ ^ 2 : ℝ) : ℂ) * ((‖F ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
            _ = (F ξ * star (F ξ)) * (F ξ * star (F ξ)) := by rw [h2]
            _ = F ξ * F ξ * star (F ξ) * star (F ξ) := by ring
        rw [hnorm4, hFs_sum, hF_sum, four_sum_mul_expand]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
          Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun a₄ _ => ?_
        have hadd : ∀ u v : ZMod q, ZMod.stdAddChar u * ZMod.stdAddChar v = ZMod.stdAddChar (u + v) :=
          fun u v => (AddChar.map_add_eq_mul ZMod.stdAddChar u v).symm
        calc ZMod.stdAddChar (-(a₁ * ξ)) * ZMod.stdAddChar (-(a₂ * ξ)) *
              ZMod.stdAddChar (a₃ * ξ) * ZMod.stdAddChar (a₄ * ξ) * ZMod.stdAddChar (x * ξ)
            = ZMod.stdAddChar (-(a₁ * ξ) + -(a₂ * ξ) + a₃ * ξ + a₄ * ξ + x * ξ) := by
              rw [hadd, hadd, hadd, hadd]
          _ = ZMod.stdAddChar ((x - a₁ - a₂ + a₃ + a₄) * ξ) := by congr 1; ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      calc ∑ a₁ ∈ A', ∑ ξ : ZMod q, ∑ a₂ ∈ A', ∑ a₃ ∈ A', ∑ a₄ ∈ A',
              ZMod.stdAddChar ((x - a₁ - a₂ + a₃ + a₄) * ξ)
          = ∑ a₁ ∈ A', ∑ a₂ ∈ A', ∑ a₃ ∈ A', ∑ a₄ ∈ A',
              ∑ ξ : ZMod q, ZMod.stdAddChar ((x - a₁ - a₂ + a₃ + a₄) * ξ) := by
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₃ _ => Finset.sum_comm
        _ = ∑ a₁ ∈ A', ∑ a₂ ∈ A', ∑ a₃ ∈ A', ∑ a₄ ∈ A',
              (if a₁ + a₂ - a₃ - a₄ = x then (q : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
              Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun a₄ _ => ?_
            rw [hchar_orth]
            have hiff : x - a₁ - a₂ + a₃ + a₄ = 0 ↔ a₁ + a₂ - a₃ - a₄ = x := by
              constructor <;> intro h <;> linear_combination -h
            by_cases h : a₁ + a₂ - a₃ - a₄ = x
            · rw [if_pos (hiff.mpr h), if_pos h]
            · rw [if_neg (mt hiff.mp h), if_neg h]
        _ = (q : ℂ) * (Q4.card : ℂ) := by
            have hprod : ∑ t ∈ A' ×ˢ A' ×ˢ A' ×ˢ A', (if t.1 + t.2.1 - t.2.2.1 - t.2.2.2 = x then (q : ℂ) else 0) =
                (q : ℂ) * (Q4.card : ℂ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            simpa only [Finset.sum_product] using hprod
    have hre := congrArg Complex.re hfour_eq
    have hlhs_re : (∑ ξ : ZMod q, ((‖F ξ‖ ^ 4 : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ)).re =
        ∑ ξ : ZMod q, ‖F ξ‖ ^ 4 * Real.cos (2 * Real.pi * ((x * ξ).val : ℝ) / (q : ℝ)) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Complex.re_ofReal_mul, stdAddChar_re_eq_cos]
    have hrhs_re : ((q : ℂ) * (Q4.card : ℂ)).re = (q : ℝ) * (Q4.card : ℝ) := by
      have : (q : ℂ) * (Q4.card : ℂ) = (((q : ℝ) * (Q4.card : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hlhs_re, hrhs_re] at hre
    -- Split sum into {0}, S, and rest = (univ.erase 0) \ S
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))] at hre
    have h0_term : ‖F 0‖ ^ 4 * Real.cos (2 * Real.pi * ((x * 0).val : ℝ) / (q : ℝ)) = (A'.card : ℝ) ^ 4 := by
      rw [hF0, Complex.norm_natCast, mul_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div,
        Real.cos_zero, mul_one]
    rw [h0_term] at hre
    have hS_sub : S ⊆ Finset.univ.erase (0 : ZMod q) := Finset.filter_subset _ _
    rw [← Finset.union_sdiff_of_subset hS_sub, Finset.sum_union Finset.disjoint_sdiff] at hre
    have hS_nn : 0 ≤ ∑ ξ ∈ S, ‖F ξ‖ ^ 4 * Real.cos (2 * Real.pi * ((x * ξ).val : ℝ) / (q : ℝ)) := by
      refine Finset.sum_nonneg fun ξ hξ => ?_
      have hcos := cos_pos_of_distInt_lt_quarter (hxS ξ hξ)
      have heq : 2 * Real.pi * (((x * ξ).val : ℝ) / (q : ℝ)) = 2 * Real.pi * ((x * ξ).val : ℝ) / (q : ℝ) := by ring
      rw [← heq]
      exact mul_nonneg (by positivity) hcos.le
    have hrest_ge : -((A'.card : ℝ) ^ 4 / 2) ≤
        ∑ ξ ∈ Finset.univ.erase 0 \ S, ‖F ξ‖ ^ 4 * Real.cos (2 * Real.pi * ((x * ξ).val : ℝ) / (q : ℝ)) := by
      have hle_abs : ∑ ξ ∈ Finset.univ.erase 0 \ S, ‖F ξ‖ ^ 4 ≤ (A'.card : ℝ) ^ 4 / 2 := by
        calc ∑ ξ ∈ Finset.univ.erase 0 \ S, ‖F ξ‖ ^ 4
            = ∑ ξ ∈ Finset.univ.erase 0 \ S, ‖F ξ‖ ^ 2 * ‖F ξ‖ ^ 2 :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ ξ ∈ Finset.univ.erase 0 \ S, ((A'.card : ℝ) ^ 3 / (2 * (q : ℝ))) * ‖F ξ‖ ^ 2 := by
              refine Finset.sum_le_sum fun ξ hξ => ?_
              have hnotS : ξ ∉ S := (Finset.mem_sdiff.mp hξ).2
              have hmemU : ξ ∈ Finset.univ.erase 0 := (Finset.mem_sdiff.mp hξ).1
              have hlt : ‖F ξ‖ ^ 2 < (A'.card : ℝ) ^ 3 / (2 * (q : ℝ)) := by
                by_contra hge; push Not at hge
                exact hnotS (Finset.mem_filter.mpr ⟨hmemU, hge⟩)
              exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
          _ = ((A'.card : ℝ) ^ 3 / (2 * (q : ℝ))) * ∑ ξ ∈ Finset.univ.erase 0 \ S, ‖F ξ‖ ^ 2 := by
              rw [← Finset.mul_sum]
          _ ≤ ((A'.card : ℝ) ^ 3 / (2 * (q : ℝ))) * ∑ ξ : ZMod q, ‖F ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
                (by positivity)
          _ = (A'.card : ℝ) ^ 4 / 2 := by
              rw [hpars]; field_simp [hq_pos.ne']
      have hcos_ge : ∀ ξ ∈ Finset.univ.erase 0 \ S,
          -(‖F ξ‖ ^ 4) ≤ ‖F ξ‖ ^ 4 * Real.cos (2 * Real.pi * ((x * ξ).val : ℝ) / (q : ℝ)) := fun ξ _ => by
        have hc := Real.neg_one_le_cos (2 * Real.pi * ((x * ξ).val : ℝ) / (q : ℝ))
        nlinarith [pow_nonneg (norm_nonneg (F ξ)) 4]
      have h1 := Finset.sum_le_sum hcos_ge
      rw [Finset.sum_neg_distrib] at h1
      linarith
    have hQ4_pos : 0 < (Q4.card : ℝ) := by
      have : 0 < (q : ℝ) * (Q4.card : ℝ) := by
        have hA4 : 0 < (A'.card : ℝ) ^ 4 := by positivity
        linarith
      exact pos_of_mul_pos_right this hq_pos.le
    have hQ4_ne : Q4.Nonempty := Finset.card_pos.mp (by exact_mod_cast hQ4_pos)
    obtain ⟨⟨a₁, a₂, a₃, a₄⟩, ht⟩ := hQ4_ne
    have ⟨hmem, heq⟩ := Finset.mem_filter.mp ht
    have ha₁ : a₁ ∈ A' := (Finset.mem_product.mp hmem).1
    have ha₂ : a₂ ∈ A' := (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1
    have ha₃ : a₃ ∈ A' := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2).1
    have ha₄ : a₄ ∈ A' := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2).2
    rw [← heq]
    have h2A1 : a₁ + a₂ ∈ 2 • A' := by
      rw [two_nsmul]; exact Finset.add_mem_add ha₁ ha₂
    have h2A2 : a₃ + a₄ ∈ 2 • A' := by
      rw [two_nsmul]; exact Finset.add_mem_add ha₃ ha₄
    have hsub : (a₁ + a₂) - (a₃ + a₄) ∈ 2 • A' - 2 • A' := Finset.sub_mem_sub h2A1 h2A2
    simpa [sub_sub] using hsub

lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) :
    Audit.A2790.distInt x ≤ |x - (k : ℝ)| := by
  unfold Audit.A2790.distInt
  have h1 := abs_sub_round x
  by_cases h : round x = k
  · rw [h]
  · have hge1 : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      have hne : round x - k ≠ 0 := sub_ne_zero.mpr h
      have h1z : 1 ≤ |round x - k| := Int.one_le_abs hne
      exact_mod_cast h1z
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have : (round x : ℝ) - (k : ℝ) = -(x - (round x : ℝ)) + (x - (k : ℝ)) := by ring
      rw [this]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    linarith

lemma distInt_add_int (x : ℝ) (k : ℤ) :
    Audit.A2790.distInt (x + (k : ℝ)) = Audit.A2790.distInt x := by
  unfold Audit.A2790.distInt
  rw [round_add_intCast, Int.cast_add]; ring_nf

lemma bohr_contains_proper_gap {q : ℕ} [Fact q.Prime] (S : Finset (ZMod q))
    (hS0 : (0 : ZMod q) ∉ S) :
    ∃ (d₀ : ℕ) (L : Fin d₀ → ℕ) (m : Fin d₀ → ZMod q),
      d₀ ≤ max 1 S.card ∧
      (∀ c : Fin d₀ → ℤ, (∀ i, |c i| ≤ (L i : ℤ)) →
        ∀ ξ ∈ S, Audit.A2790.distInt ((((∑ i, (c i : ZMod q) * m i) * ξ).val : ℝ) / (q : ℝ)) < 1 / 4) ∧
      Set.InjOn (fun c : Fin d₀ → ℤ => ∑ i, (c i : ZMod q) * m i)
        {c | ∀ i, |c i| ≤ (L i : ℤ)} ∧
      (q : ℝ) / ((8 * ((max 1 S.card : ℕ) : ℝ)) ^ (max 1 S.card) *
        (2 : ℝ) ^ ((max 1 S.card) * ((max 1 S.card) - 1) / 2)) ≤
        ∏ i : Fin d₀, (2 * (L i : ℝ) + 1) := by
  classical
  have hq_prime : q.Prime := Fact.out
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · -- Empty S: trivial 1D progression {c * 1 : |c| <= (q - 1) / 2}
    refine ⟨1, fun _ => (q - 1) / 2, fun _ => 1, le_rfl, fun _ _ _ hξ => absurd hξ (Finset.notMem_empty _), ?_, ?_⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      funext i; fin_cases i
      change c₁ 0 = c₂ 0
      have h1 : |c₁ 0| ≤ (((q - 1) / 2 : ℕ) : ℤ) := hc₁ 0
      have h2 : |c₂ 0| ≤ (((q - 1) / 2 : ℕ) : ℤ) := hc₂ 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one] at heq
      have hdiff : ((c₁ 0 - c₂ 0 : ℤ) : ZMod q) = 0 := by rw [Int.cast_sub, heq, sub_self]
      have hdvd : (q : ℤ) ∣ c₁ 0 - c₂ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hdiff
      have habs : |c₁ 0 - c₂ 0| < (q : ℤ) := by
        have hle := abs_sub (c₁ 0) (c₂ 0)
        have hq2 : 2 * ((q - 1) / 2) < q := by have := hq_prime.two_le; omega
        have hq2z : 2 * (((q - 1) / 2 : ℕ) : ℤ) < (q : ℤ) := by exact_mod_cast hq2
        linarith
      by_contra hne
      have hdvd_abs : (q : ℤ) ∣ |c₁ 0 - c₂ 0| := by
        rcases le_or_gt 0 (c₁ 0 - c₂ 0) with h | h
        · rwa [abs_of_nonneg h]
        · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
      have := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) hdvd_abs
      linarith
    · simp only [Finset.card_empty, Nat.max_eq_left (Nat.zero_le 1), Nat.sub_self, mul_zero,
        Nat.zero_div, pow_zero, pow_one, mul_one, Nat.cast_one, Finset.univ_unique,
        Fin.default_eq_zero, Finset.prod_singleton]
      have hq2 : q ≤ 8 * (2 * ((q - 1) / 2) + 1) := by have := hq_prime.two_le; omega
      have hq2r : (q : ℝ) ≤ 8 * (2 * (((q - 1) / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast hq2
      rw [div_le_iff₀ (by norm_num)]
      linarith
  · -- Nonempty S: d₀ = S.card >= 1
    set d₀ := S.card
    have hd₀_pos : 1 ≤ d₀ := hS_ne.card_pos
    have hmax_eq : max 1 d₀ = d₀ := max_eq_right hd₀_pos
    let eS : Fin d₀ ≃ S := (Fintype.equivFinOfCardEq (by simp [d₀])).symm
    let ξ : Fin d₀ → ZMod q := fun k => (eS k).val
    have hξ_ne : ∀ k : Fin d₀, ξ k ≠ 0 := fun k h0 => hS0 (h0 ▸ (eS k).property)
    let η : Fin d₀ → ZMod q := fun k => ξ k * (ξ ⟨0, by omega⟩)⁻¹
    have hη0 : η ⟨0, by omega⟩ = 1 := mul_inv_cancel₀ (hξ_ne ⟨0, by omega⟩)
    let b₀ : Fin d₀ → Fin d₀ → ℝ := fun i k =>
      if i.val = 0 then ((η k).val : ℝ) / (q : ℝ)
      else if i = k then 1 else 0
    have hb₀_tri : (Matrix.of b₀).BlockTriangular id := by
      intro i k hik
      change k < i at hik
      have hi0 : i.val ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le k.val) hik)
      simp [b₀, hi0, (ne_of_lt hik).symm]
    have hb₀_det : (Matrix.of b₀).det = 1 / (q : ℝ) := by
      rw [Matrix.det_of_upperTriangular hb₀_tri]
      have h0mem : (⟨0, by omega⟩ : Fin d₀) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ h0mem]
      have h0val : Matrix.of b₀ ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 / (q : ℝ) := by
        simp only [Matrix.of_apply, b₀, ite_true, hη0]
        have h1val : (1 : ZMod q).val = 1 := ZMod.val_one q
        rw [h1val, Nat.cast_one]
      have hrest1 : ∏ i ∈ Finset.univ.erase ⟨0, by omega⟩, Matrix.of b₀ i i = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [b₀, hne]
      rw [h0val, hrest1, mul_one]
    have hb₀_gd : Real.sqrt (gramDet b₀) = 1 / (q : ℝ) := by
      rw [gramDet_square, hb₀_det, Real.sqrt_sq (by positivity)]
    have hb₀_li : LinearIndependent ℝ b₀ :=
      linearIndependent_of_gramDet_pos (by rw [gramDet_square, hb₀_det]; positivity)
    obtain ⟨C, hCdet, _, hC_prod⟩ := hermite_reduced_basis b₀ hb₀_li (R := Real.sqrt (d₀ : ℝ) + 1)
      (by positivity) ⟨b₀, fun j => ⟨⟨Pi.single j 1, by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro hj; exact absurd (Finset.mem_univ j) hj⟩, by
        have hsq : vecNormSq (b₀ j) ≤ (d₀ : ℝ) := by
          unfold vecNormSq
          calc ∑ k : Fin d₀, (b₀ j k) ^ 2
              ≤ ∑ _k : Fin d₀, (1 : ℝ) := by
                refine Finset.sum_le_sum fun k _ => ?_
                dsimp only [b₀]
                split_ifs
                · have hle1 : ((η k).val : ℝ) / (q : ℝ) ≤ 1 :=
                    (div_le_one hq_pos).mpr (by exact_mod_cast (η k).val_lt.le)
                  have hnn : 0 ≤ ((η k).val : ℝ) / (q : ℝ) := by positivity
                  nlinarith
                · norm_num
                · norm_num
            _ = (d₀ : ℝ) := by simp
        exact le_trans (Real.sqrt_le_sqrt hsq) (by linarith)⟩, hb₀_li⟩
    let g : Fin d₀ → Fin d₀ → ℝ := fun i => ∑ j, (C i j : ℝ) • b₀ j
    have hg_li : LinearIndependent ℝ g := by
      apply linearIndependent_of_gramDet_pos
      have h1 := gramDet_mul_left (C.map (Int.castRingHom ℝ)) b₀
      have hdet_r : |(C.map (Int.castRingHom ℝ)).det| = 1 := by
        have h1 : (C.map (Int.castRingHom ℝ)).det = (C.det : ℝ) :=
          (RingHom.map_det (Int.castRingHom ℝ) C).symm
        rw [h1]
        exact_mod_cast hCdet
      have hsq1 : (C.map (Int.castRingHom ℝ)).det ^ 2 = 1 := by rw [← sq_abs, hdet_r, one_pow]
      rw [hsq1, one_mul] at h1
      have : g = fun i => ∑ j, (C.map (Int.castRingHom ℝ)) i j • b₀ j := rfl
      rw [this, h1]
      exact gramDet_pos_of_linearIndependent hb₀_li
    have hg_pos : ∀ i, 0 < vecNorm (g i) := fun i => (vecNorm_pos_iff _).mpr (hg_li.ne_zero i)
    let L : Fin d₀ → ℕ := fun i => Nat.floor (1 / (8 * (d₀ : ℝ) * vecNorm (g i)))
    let m : Fin d₀ → ZMod q := fun i => (C i ⟨0, by omega⟩ : ZMod q) * (ξ ⟨0, by omega⟩)⁻¹
    -- Key congruence: for any c : Fin d₀ → ℤ and k : Fin d₀, ((∑ c_i m_i) * ξ k).val / q - ∑ c_i * g i k ∈ ℤ
    have hcong : ∀ (c : Fin d₀ → ℤ) (k : Fin d₀),
        ∃ t : ℤ, (((∑ i, (c i : ZMod q) * m i) * ξ k).val : ℝ) / (q : ℝ) =
          (∑ i, (c i : ℝ) * g i k) + (t : ℝ) := by
      intro c k
      have hg_k : ∀ i : Fin d₀, ∃ r_i : ℤ,
          g i k = (C i ⟨0, by omega⟩ : ℝ) * (((η k).val : ℝ) / (q : ℝ)) + (r_i : ℝ) := by
        intro i
        dsimp only [g]
        have hd₀_gt0 : 0 < d₀ := by omega
        rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hd₀_gt0⟩ : Fin d₀))]
        refine ⟨∑ j ∈ Finset.univ.erase (⟨0, hd₀_gt0⟩ : Fin d₀), if j = k then C i j else 0, ?_⟩
        have h0 : ((C i ⟨0, hd₀_gt0⟩ : ℝ) • b₀ ⟨0, hd₀_gt0⟩) k =
            (C i ⟨0, hd₀_gt0⟩ : ℝ) * (((η k).val : ℝ) / (q : ℝ)) := by
          simp [b₀]
        have hrest : ∑ j ∈ Finset.univ.erase (⟨0, hd₀_gt0⟩ : Fin d₀), ((C i j : ℝ) • b₀ j) k =
            ((∑ j ∈ Finset.univ.erase (⟨0, hd₀_gt0⟩ : Fin d₀), if j = k then C i j else 0 : ℤ) : ℝ) := by
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          by_cases hjk : j = k
          · subst hjk; simp [b₀, hj0]
          · simp [b₀, hj0, hjk]
        rw [h0, hrest]
      choose r hr using hg_k
      set x := ∑ i, (c i : ZMod q) * m i
      have hx_cast : ((∑ i : Fin d₀, c i * C i ⟨0, by omega⟩ * ((η k).val : ℤ) : ℤ) : ZMod q) = x * ξ k := by
        dsimp only [x, m, η]
        rw [Finset.sum_mul, Int.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
      have hdvd : (q : ℤ) ∣ (((x * ξ k).val : ℤ) - ∑ i : Fin d₀, c i * C i ⟨0, by omega⟩ * ((η k).val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          ZMod.natCast_zmod_val, hx_cast, sub_self]
      obtain ⟨s, hs⟩ := hdvd
      refine ⟨s - ∑ i : Fin d₀, c i * r i, ?_⟩
      have hsr : ((x * ξ k).val : ℝ) =
          (∑ i : Fin d₀, (c i : ℝ) * (C i ⟨0, by omega⟩ : ℝ) * ((η k).val : ℝ)) + (q : ℝ) * (s : ℝ) := by
        have h1 : ((x * ξ k).val : ℤ) = (∑ i : Fin d₀, c i * C i ⟨0, by omega⟩ * ((η k).val : ℤ)) + (q : ℤ) * s := by
          linarith
        have h2 : (((x * ξ k).val : ℤ) : ℝ) = _ := congrArg (Int.cast (R := ℝ)) h1
        simpa [Int.cast_sum, Int.cast_mul] using h2
      have hsum_g : ∑ i : Fin d₀, (c i : ℝ) * g i k =
          (∑ i : Fin d₀, (c i : ℝ) * (C i ⟨0, by omega⟩ : ℝ) * (((η k).val : ℝ) / (q : ℝ))) +
            ∑ i : Fin d₀, (c i : ℝ) * (r i : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [hr i]; ring
      rw [hsr, add_div, mul_div_cancel_left₀ _ hq_pos.ne', hsum_g, Int.cast_sub, Int.cast_sum]
      simp only [Int.cast_mul, Finset.sum_div]
      have hdiv_eq : ∑ i : Fin d₀, (c i : ℝ) * (C i ⟨0, by omega⟩ : ℝ) * ((η k).val : ℝ) / (q : ℝ) =
          ∑ i : Fin d₀, (c i : ℝ) * (C i ⟨0, by omega⟩ : ℝ) * (((η k).val : ℝ) / (q : ℝ)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hdiv_eq]; ring
    refine ⟨d₀, L, m, by omega, ?_, ?_, ?_⟩
    · -- Bohr membership < 1/4
      intro c hc s hs
      set k := eS.symm ⟨s, hs⟩
      have hξk : ξ k = s := by simp [ξ, k]
      rw [← hξk]
      obtain ⟨t, ht⟩ := hcong c k
      rw [ht, distInt_add_int]
      have hle : Audit.A2790.distInt (∑ i, (c i : ℝ) * g i k) ≤ |∑ i, (c i : ℝ) * g i k| := by
        simpa using distInt_le_abs_sub_int (∑ i, (c i : ℝ) * g i k) 0
      have habs : |∑ i, (c i : ℝ) * g i k| ≤ 1 / 8 := by
        calc |∑ i, (c i : ℝ) * g i k|
            ≤ ∑ i : Fin d₀, |(c i : ℝ) * g i k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d₀, (1 / (8 * (d₀ : ℝ))) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              have hci : |(c i : ℝ)| ≤ (L i : ℝ) := by exact_mod_cast hc i
              have hg_nn : 0 ≤ vecNorm (g i) := vecNorm_nonneg (g i)
              have hLi : (L i : ℝ) ≤ 1 / (8 * (d₀ : ℝ) * vecNorm (g i)) := Nat.floor_le (by positivity)
              have hgik : |g i k| ≤ vecNorm (g i) := abs_apply_le_vecNorm (g i) k
              calc |(c i : ℝ)| * |g i k|
                  ≤ (1 / (8 * (d₀ : ℝ) * vecNorm (g i))) * vecNorm (g i) :=
                    mul_le_mul (le_trans hci hLi) hgik (abs_nonneg _) (by positivity)
                _ = 1 / (8 * (d₀ : ℝ)) := by
                    have hgn := (hg_pos i).ne'
                    have hd0n : (d₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₀ ≠ 0)
                    field_simp [hgn, hd0n]
          _ = 1 / 8 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hd0n : (d₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₀ ≠ 0)
              field_simp [hd0n]
      linarith
    · -- Injectivity on |c i| <= L i
      intro c₁ hc₁ c₂ hc₂ heq
      have hdiff_zero : ∀ k : Fin d₀, ∑ i : Fin d₀, ((c₁ i - c₂ i : ℤ) : ℝ) * g i k = 0 := by
        intro k
        obtain ⟨t₁, ht₁⟩ := hcong c₁ k
        obtain ⟨t₂, ht₂⟩ := hcong c₂ k
        have heq_val : (((∑ i, (c₁ i : ZMod q) * m i) * ξ k).val : ℝ) / (q : ℝ) =
            (((∑ i, (c₂ i : ZMod q) * m i) * ξ k).val : ℝ) / (q : ℝ) := by
          dsimp only at heq
          rw [heq]
        rw [ht₁, ht₂] at heq_val
        have hint : ∑ i : Fin d₀, ((c₁ i - c₂ i : ℤ) : ℝ) * g i k = ((t₂ - t₁ : ℤ) : ℝ) := by
          have : ∑ i : Fin d₀, ((c₁ i - c₂ i : ℤ) : ℝ) * g i k =
              (∑ i : Fin d₀, (c₁ i : ℝ) * g i k) - ∑ i : Fin d₀, (c₂ i : ℝ) * g i k := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by push_cast; ring
          rw [this, Int.cast_sub]; linarith
        have habs : |∑ i : Fin d₀, ((c₁ i - c₂ i : ℤ) : ℝ) * g i k| ≤ 1 / 4 := by
          calc |∑ i : Fin d₀, ((c₁ i - c₂ i : ℤ) : ℝ) * g i k|
              ≤ ∑ i : Fin d₀, |((c₁ i - c₂ i : ℤ) : ℝ) * g i k| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin d₀, (1 / (4 * (d₀ : ℝ))) := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul]
                have hc12 : |((c₁ i - c₂ i : ℤ) : ℝ)| ≤ 2 * (L i : ℝ) := by
                  have h1 : |(c₁ i : ℝ)| ≤ (L i : ℝ) := by exact_mod_cast hc₁ i
                  have h2 : |(c₂ i : ℝ)| ≤ (L i : ℝ) := by exact_mod_cast hc₂ i
                  have h3 := abs_sub (c₁ i : ℝ) (c₂ i : ℝ)
                  push_cast; linarith
                have hg_nn : 0 ≤ vecNorm (g i) := vecNorm_nonneg (g i)
                have hLi : (L i : ℝ) ≤ 1 / (8 * (d₀ : ℝ) * vecNorm (g i)) := Nat.floor_le (by positivity)
                have hgik : |g i k| ≤ vecNorm (g i) := abs_apply_le_vecNorm (g i) k
                calc |((c₁ i - c₂ i : ℤ) : ℝ)| * |g i k|
                    ≤ (2 * (1 / (8 * (d₀ : ℝ) * vecNorm (g i)))) * vecNorm (g i) :=
                      mul_le_mul (le_trans hc12 (by linarith)) hgik (abs_nonneg _) (by positivity)
                  _ = 1 / (4 * (d₀ : ℝ)) := by
                      have hgn := (hg_pos i).ne'
                      have hd0n : (d₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₀ ≠ 0)
                      field_simp [hgn, hd0n]; ring
            _ = 1 / 4 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hd0n : (d₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₀ ≠ 0)
                field_simp [hd0n]
        rw [hint] at habs ⊢
        have ht0 : t₂ - t₁ = 0 := by
          have hlt1 : |(t₂ - t₁ : ℤ)| < 1 := by
            have hr : ((|(t₂ - t₁ : ℤ)| : ℤ) : ℝ) < (1 : ℝ) := by
              rw [Int.cast_abs]; linarith
            exact_mod_cast hr
          exact Int.abs_lt_one_iff.mp hlt1
        rw [ht0, Int.cast_zero]
      have hvec0 : ∑ i : Fin d₀, ((c₁ i - c₂ i : ℤ) : ℝ) • g i = 0 := by
        funext k; simpa [Finset.sum_apply] using hdiff_zero k
      have hlin := (Fintype.linearIndependent_iff.mp hg_li) (fun i => ((c₁ i - c₂ i : ℤ) : ℝ)) hvec0
      funext i
      have : (c₁ i - c₂ i : ℤ) = 0 := by exact_mod_cast hlin i
      omega
    · -- Size lower bound
      rw [hmax_eq]
      have hterm : ∀ i : Fin d₀, 1 / (8 * (d₀ : ℝ) * vecNorm (g i)) ≤ 2 * (L i : ℝ) + 1 := by
        intro i
        have hfl := Nat.lt_floor_add_one (1 / (8 * (d₀ : ℝ) * vecNorm (g i)))
        have hnn : (0 : ℝ) ≤ (L i : ℝ) := Nat.cast_nonneg _
        dsimp only [L]; linarith
      have hprod_ge : ∏ i : Fin d₀, (1 / (8 * (d₀ : ℝ) * vecNorm (g i))) ≤
          ∏ i : Fin d₀, (2 * (L i : ℝ) + 1) :=
        finset_prod_le_prod_real Finset.univ _ _ (fun i _ => by have := hg_pos i; positivity) fun i _ => hterm i
      have hprod_eq : ∏ i : Fin d₀, (1 / (8 * (d₀ : ℝ) * vecNorm (g i))) =
          1 / ((8 * (d₀ : ℝ)) ^ d₀ * ∏ i : Fin d₀, vecNorm (g i)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod_eq] at hprod_ge
      rw [hb₀_gd] at hC_prod
      have hprod_pos : 0 < ∏ i : Fin d₀, vecNorm (g i) := Finset.prod_pos fun i _ => hg_pos i
      have hd0_pos_r : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd₀_pos
      have h1 : (q : ℝ) / ((8 * (d₀ : ℝ)) ^ d₀ * (2 : ℝ) ^ (d₀ * (d₀ - 1) / 2)) ≤
          1 / ((8 * (d₀ : ℝ)) ^ d₀ * ∏ i : Fin d₀, vecNorm (g i)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hC_prod (show (0 : ℝ) ≤ (q : ℝ) * (8 * (d₀ : ℝ)) ^ d₀ by positivity)
        have hrhs : (q : ℝ) * (8 * (d₀ : ℝ)) ^ d₀ * ((2 : ℝ) ^ (d₀ * (d₀ - 1) / 2) * (1 / (q : ℝ))) =
            (8 * (d₀ : ℝ)) ^ d₀ * (2 : ℝ) ^ (d₀ * (d₀ - 1) / 2) := by
          field_simp [hq_pos.ne']
        linarith
      exact le_trans h1 hprod_ge

open scoped Pointwise in
lemma freiman_nonproper_gap {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (hA : A.Nonempty)
    {K : ℝ} (hK1 : 1 ≤ K) (hK : ((A + A).card : ℝ) ≤ K * (A.card : ℝ))
    (hp_big : 100 * K ^ 16 * (A.card : ℝ) + 100 < (p : ℝ)) :
    ∃ (d : ℕ) (N : Fin d → ℕ) (v : Fin d → ZMod p),
      d ≤ (Nat.ceil (2 * (128 * K ^ 16 + 256) ^ 2) + 1) +
        Nat.ceil (K ^ 5 * (8 * ((Nat.ceil (2 * (128 * K ^ 16 + 256) ^ 2) + 1 : ℕ) : ℝ)) ^
          (Nat.ceil (2 * (128 * K ^ 16 + 256) ^ 2) + 1) *
          (2 : ℝ) ^ ((Nat.ceil (2 * (128 * K ^ 16 + 256) ^ 2) + 1) ^ 2)) ∧
      (∀ a ∈ A, ∃ c : Fin d → ℤ, (∀ i, |c i| ≤ (N i : ℤ)) ∧ a = ∑ i, (c i : ZMod p) * v i) ∧
      (∏ i : Fin d, (2 * (N i : ℝ) + 1)) ≤
        (3 : ℝ) ^ (Nat.ceil (K ^ 5 * (8 * ((Nat.ceil (2 * (128 * K ^ 16 + 256) ^ 2) + 1 : ℕ) : ℝ)) ^
          (Nat.ceil (2 * (128 * K ^ 16 + 256) ^ 2) + 1) *
          (2 : ℝ) ^ ((Nat.ceil (2 * (128 * K ^ 16 + 256) ^ 2) + 1) ^ 2))) *
        (2 : ℝ) ^ (Nat.ceil (2 * (128 * K ^ 16 + 256) ^ 2) + 1) *
        (K ^ 4 * (A.card : ℝ)) := by
  classical
  obtain ⟨q, hq_fact, a₀, A₁, lam, hlam_ne, ha₀, hA₁_sub, hA₁_card, hA_le_q_nat, hq_le, hq_lt_p, hsmall, hnodiv⟩ :=
    ruzsa_modeling hA hK1 hK hp_big
  let B₀ : Finset (ZMod p) := A₁.image (· - a₀)
  let φ : ZMod p → ZMod q := fun x => (centeredRep p (lam * x) : ZMod q)
  let A' : Finset (ZMod q) := B₀.image φ
  have hB₀_ne : B₀.Nonempty := ⟨0, Finset.mem_image.mpr ⟨a₀, ha₀, sub_self a₀⟩⟩
  have hA'_ne : A'.Nonempty := hB₀_ne.image φ
  -- Freiman 8-isomorphism property on B₀
  have hphi_lin : ∀ (t : ℕ) (xs : Fin t → ZMod p) (sgns : Fin t → ℤ),
      t ≤ 16 → (∀ i, xs i ∈ B₀) → (∀ i, |sgns i| ≤ 1) →
      φ (∑ i, (sgns i : ZMod p) * xs i) = ∑ i, (sgns i : ZMod q) * φ (xs i) := by
    intro t xs sgns ht hxs hsgns
    set S_int : ℤ := ∑ i : Fin t, sgns i * centeredRep p (lam * xs i)
    have hS_cast : (S_int : ZMod p) = lam * ∑ i, (sgns i : ZMod p) * xs i := by
      dsimp only [S_int]
      rw [Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Int.cast_mul, centeredRep_cast]; ring
    have hS_small : 2 * |S_int| < (p : ℤ) := by
      have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have h1 : 32 * |S_int| ≤ ∑ i : Fin t, 32 * |centeredRep p (lam * xs i)| := by
        calc 32 * |S_int|
            ≤ 32 * ∑ i : Fin t, |sgns i * centeredRep p (lam * xs i)| :=
              Int.mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
          _ = ∑ i : Fin t, 32 * (|sgns i| * |centeredRep p (lam * xs i)|) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [abs_mul]
          _ ≤ ∑ i : Fin t, 32 * |centeredRep p (lam * xs i)| := by
              refine Finset.sum_le_sum fun i _ => ?_
              have : |sgns i| * |centeredRep p (lam * xs i)| ≤ 1 * |centeredRep p (lam * xs i)| :=
                Int.mul_le_mul_of_nonneg_right (hsgns i) (abs_nonneg _)
              linarith
      have h2 : ∑ i : Fin t, 32 * |centeredRep p (lam * xs i)| ≤ (t : ℤ) * (p : ℤ) := by
        calc ∑ i : Fin t, 32 * |centeredRep p (lam * xs i)|
            ≤ ∑ _i : Fin t, (p : ℤ) := Finset.sum_le_sum fun i _ => le_of_lt (hsmall (xs i) (hxs i))
          _ = (t : ℤ) * (p : ℤ) := by simp
      have h3 : 32 * |S_int| < 16 * (p : ℤ) ∨ t = 0 := by
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · exact Or.inr rfl
        · left
          have hlt : ∑ i : Fin t, 32 * |centeredRep p (lam * xs i)| < ∑ _i : Fin t, (p : ℤ) :=
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp htpos))
              fun i _ => hsmall (xs i) (hxs i)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
          have htz : (t : ℤ) * (p : ℤ) ≤ 16 * (p : ℤ) :=
            Int.mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hp_pos.le
          linarith
      rcases h3 with hlt | rfl
      · linarith
      · simp only [S_int, Finset.univ_eq_empty, Finset.sum_empty, abs_zero, mul_zero]; exact hp_pos
    dsimp only [φ]
    rw [← hS_cast, centeredRep_of_int hS_small]
    dsimp only [S_int]
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul]
  have hphi_inj_B₀ : Set.InjOn φ (B₀ : Set (ZMod p)) := by
    intro x hx y hy heq
    have hdiff : x - y ∈ 8 • A - 8 • A := by
      rcases Finset.mem_image.mp hx with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨a₂, ha₂, rfl⟩
      have h1 : a₁ - a₀ - (a₂ - a₀) = a₁ - a₂ := by ring
      rw [h1]
      have hmem1 : a₁ + 7 • a₀ ∈ 8 • A := by
        rw [show (8 : ℕ) = 1 + 7 by rfl, add_nsmul, one_nsmul]
        exact Finset.add_mem_add (hA₁_sub ha₁) (Finset.nsmul_mem_nsmul (hA₁_sub ha₀))
      have hmem2 : a₂ + 7 • a₀ ∈ 8 • A := by
        rw [show (8 : ℕ) = 1 + 7 by rfl, add_nsmul, one_nsmul]
        exact Finset.add_mem_add (hA₁_sub ha₂) (Finset.nsmul_mem_nsmul (hA₁_sub ha₀))
      have := Finset.sub_mem_sub hmem1 hmem2
      simpa [add_sub_add_right_eq_sub] using this
    have hphi_sub : φ (x - y) = 0 := by
      have hlin := hphi_lin 2 ![x, y] ![1, -1] (by decide)
        (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> norm_num)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
        Int.cast_neg, one_mul, neg_mul, ← sub_eq_add_neg] at hlin
      rw [hlin, heq, sub_self]
    have hdvd : (q : ℤ) ∣ centeredRep p (lam * (x - y)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hphi_sub
    by_contra hne
    exact hnodiv (x - y) hdiff (sub_ne_zero.mpr hne) hdvd
  have hA'_card : A.card ≤ 32 * A'.card := by
    have hB_card : B₀.card = A₁.card :=
      Finset.card_image_of_injective A₁ (fun x y h => sub_left_injective h)
    have hA'_eq : A'.card = B₀.card := Finset.card_image_of_injOn hphi_inj_B₀
    omega
  -- Apply Bogolyubov to A' in ZMod q
  obtain ⟨hS_card, hS_bog⟩ := bogolyubov_zmod hA'_ne
  let f : ZMod q → ℂ := fun x => if x ∈ A' then 1 else 0
  let S : Finset (ZMod q) := (Finset.univ.erase 0).filter
    (fun ξ => (A'.card : ℝ) ^ 3 / (2 * (q : ℝ)) ≤ ‖ZMod.dft f ξ‖ ^ 2)
  have hS0 : (0 : ZMod q) ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hS_bound : S.card ≤ Nat.ceil (2 * (128 * K ^ 16 + 256) ^ 2) := by
    have hq_div : (q : ℝ) / (A'.card : ℝ) ≤ 128 * K ^ 16 + 256 := by
      have hA'_pos : (0 : ℝ) < (A'.card : ℝ) := by exact_mod_cast hA'_ne.card_pos
      have hA_le : (A.card : ℝ) ≤ 32 * (A'.card : ℝ) := by exact_mod_cast hA'_card
      have hA'_ge1 : (1 : ℝ) ≤ (A'.card : ℝ) := by exact_mod_cast hA'_ne.card_pos
      rw [div_le_iff₀ hA'_pos]
      nlinarith [hq_le, one_le_pow₀ (n := 16) hK1]
    have h1 : (S.card : ℝ) ≤ 2 * (128 * K ^ 16 + 256) ^ 2 :=
      le_trans hS_card (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hq_div 2) (by norm_num))
    exact_mod_cast le_trans h1 (Nat.le_ceil _)
  obtain ⟨d₀, L, m, hd₀_le, hbohr, hinj_Q, hQ_size⟩ := bohr_contains_proper_gap S hS0
  set D0_bd : ℕ := Nat.ceil (2 * (128 * K ^ 16 + 256) ^ 2) + 1
  have hd₀_le_bd : d₀ ≤ D0_bd := by dsimp only [D0_bd]; omega
  have hmax_le_bd : max 1 S.card ≤ D0_bd := by dsimp only [D0_bd]; omega
  -- Helper: every element of 2 • A' - 2 • A' lifts to 2 • B₀ - 2 • B₀ under φ
  have hphi_22 : ∀ z ∈ 2 • B₀ - 2 • B₀, φ z ∈ 2 • A' - 2 • A' := by
    intro z hz
    rcases Finset.mem_sub.mp hz with ⟨u, hu, v, hv, rfl⟩
    rw [two_nsmul] at hu hv
    rcases Finset.mem_add.mp hu with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    rcases Finset.mem_add.mp hv with ⟨b₃, hb₃, b₄, hb₄, rfl⟩
    have hlin := hphi_lin 4 ![b₁, b₂, b₃, b₄] ![1, 1, -1, -1] (by decide)
      (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> norm_num)
    simp [Fin.sum_univ_four] at hlin
    have heq : b₁ + b₂ - (b₃ + b₄) = b₁ + b₂ + -b₃ + -b₄ := by ring
    have heq' : φ b₁ + φ b₂ + -φ b₃ + -φ b₄ = (φ b₁ + φ b₂) - (φ b₃ + φ b₄) := by ring
    rw [heq, hlin, heq']
    exact Finset.sub_mem_sub (by rw [two_nsmul]; exact Finset.add_mem_add (Finset.mem_image_of_mem φ hb₁) (Finset.mem_image_of_mem φ hb₂))
      (by rw [two_nsmul]; exact Finset.add_mem_add (Finset.mem_image_of_mem φ hb₃) (Finset.mem_image_of_mem φ hb₄))
  have hlift_22 : ∀ w ∈ 2 • A' - 2 • A', ∃ z ∈ 2 • B₀ - 2 • B₀, φ z = w := by
    intro w hw
    rcases Finset.mem_sub.mp hw with ⟨u, hu, v, hv, rfl⟩
    rw [two_nsmul] at hu hv
    rcases Finset.mem_add.mp hu with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rcases Finset.mem_add.mp hv with ⟨y₃, hy₃, y₄, hy₄, rfl⟩
    rcases Finset.mem_image.mp hy₁ with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨b₂, hb₂, rfl⟩
    rcases Finset.mem_image.mp hy₃ with ⟨b₃, hb₃, rfl⟩
    rcases Finset.mem_image.mp hy₄ with ⟨b₄, hb₄, rfl⟩
    refine ⟨(b₁ + b₂) - (b₃ + b₄), Finset.sub_mem_sub (by rw [two_nsmul]; exact Finset.add_mem_add hb₁ hb₂)
      (by rw [two_nsmul]; exact Finset.add_mem_add hb₃ hb₄), ?_⟩
    have hlin := hphi_lin 4 ![b₁, b₂, b₃, b₄] ![1, 1, -1, -1] (by decide)
      (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> norm_num)
    simp [Fin.sum_univ_four] at hlin
    have heq : b₁ + b₂ - (b₃ + b₄) = b₁ + b₂ + -b₃ + -b₄ := by ring
    have heq' : φ b₁ + φ b₂ + -φ b₃ + -φ b₄ = (φ b₁ + φ b₂) - (φ b₃ + φ b₄) := by ring
    rw [heq, hlin, heq']
  -- Freiman additivity on 2B₀ - 2B₀ (since 6 <= 8)
  have hphi_add_22 : ∀ z₁ ∈ 2 • B₀ - 2 • B₀, ∀ z₂ ∈ 2 • B₀ - 2 • B₀, ∀ z₃ ∈ 2 • B₀ - 2 • B₀,
      φ z₁ + φ z₂ = φ z₃ → z₁ + z₂ = z₃ := by
    intro z₁ hz₁ z₂ hz₂ z₃ hz₃ heq
    have hdecomp : ∀ z ∈ 2 • B₀ - 2 • B₀, ∃ b₁ b₂ b₃ b₄,
        b₁ ∈ B₀ ∧ b₂ ∈ B₀ ∧ b₃ ∈ B₀ ∧ b₄ ∈ B₀ ∧ z = b₁ + b₂ - b₃ - b₄ := by
      intro z hz
      rcases Finset.mem_sub.mp hz with ⟨u, hu, v, hv, rfl⟩
      rw [two_nsmul] at hu hv
      rcases Finset.mem_add.mp hu with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      rcases Finset.mem_add.mp hv with ⟨b₃, hb₃, b₄, hb₄, rfl⟩
      exact ⟨b₁, b₂, b₃, b₄, hb₁, hb₂, hb₃, hb₄, by ring⟩
    obtain ⟨a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, rfl⟩ := hdecomp z₁ hz₁
    obtain ⟨b₁, b₂, b₃, b₄, hb₁, hb₂, hb₃, hb₄, rfl⟩ := hdecomp z₂ hz₂
    obtain ⟨c₁, c₂, c₃, c₄, hc₁, hc₂, hc₃, hc₄, rfl⟩ := hdecomp z₃ hz₃
    set diff := (a₁ + a₂ - a₃ - a₄) + (b₁ + b₂ - b₃ - b₄) - (c₁ + c₂ - c₃ - c₄)
    have hdiff_in : diff ∈ 8 • A - 8 • A := by
      have hB_in : ∀ x ∈ B₀, ∃ a ∈ A, x = a - a₀ := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩; exact ⟨a, hA₁_sub ha, rfl⟩
      obtain ⟨u₁, hu₁, rfl⟩ := hB_in a₁ ha₁; obtain ⟨u₂, hu₂, rfl⟩ := hB_in a₂ ha₂
      obtain ⟨u₃, hu₃, rfl⟩ := hB_in a₃ ha₃; obtain ⟨u₄, hu₄, rfl⟩ := hB_in a₄ ha₄
      obtain ⟨v₁, hv₁, rfl⟩ := hB_in b₁ hb₁; obtain ⟨v₂, hv₂, rfl⟩ := hB_in b₂ hb₂
      obtain ⟨v₃, hv₃, rfl⟩ := hB_in b₃ hb₃; obtain ⟨v₄, hv₄, rfl⟩ := hB_in b₄ hb₄
      obtain ⟨w₁, hw₁, rfl⟩ := hB_in c₁ hc₁; obtain ⟨w₂, hw₂, rfl⟩ := hB_in c₂ hc₂
      obtain ⟨w₃, hw₃, rfl⟩ := hB_in c₃ hc₃; obtain ⟨w₄, hw₄, rfl⟩ := hB_in c₄ hc₄
      have hpos_mem : u₁ + u₂ + v₁ + v₂ + w₃ + w₄ + 2 • a₀ ∈ 8 • A := by
        have h6 : u₁ + u₂ + v₁ + v₂ + w₃ + w₄ ∈ 6 • A := by
          have : (6 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 := rfl
          rw [this, add_nsmul, add_nsmul, add_nsmul, add_nsmul, add_nsmul, one_nsmul]
          exact Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add
            (Finset.add_mem_add (Finset.add_mem_add hu₁ hu₂) hv₁) hv₂) hw₃) hw₄
        rw [show (8 : ℕ) = 6 + 2 by rfl, add_nsmul]
        exact Finset.add_mem_add h6 (Finset.nsmul_mem_nsmul (hA₁_sub ha₀))
      have hneg_mem : u₃ + u₄ + v₃ + v₄ + w₁ + w₂ + 2 • a₀ ∈ 8 • A := by
        have h6 : u₃ + u₄ + v₃ + v₄ + w₁ + w₂ ∈ 6 • A := by
          have : (6 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 := rfl
          rw [this, add_nsmul, add_nsmul, add_nsmul, add_nsmul, add_nsmul, one_nsmul]
          exact Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add
            (Finset.add_mem_add (Finset.add_mem_add hu₃ hu₄) hv₃) hv₄) hw₁) hw₂
        rw [show (8 : ℕ) = 6 + 2 by rfl, add_nsmul]
        exact Finset.add_mem_add h6 (Finset.nsmul_mem_nsmul (hA₁_sub ha₀))
      have hsub := Finset.sub_mem_sub hpos_mem hneg_mem
      have hrew : (u₁ + u₂ + v₁ + v₂ + w₃ + w₄ + 2 • a₀) - (u₃ + u₄ + v₃ + v₄ + w₁ + w₂ + 2 • a₀) = diff := by
        dsimp only [diff]; ring
      rwa [hrew] at hsub
    have hphi_diff : φ diff = 0 := by
      let xs : Fin 12 → ZMod p := ![a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, c₁, c₂, c₃, c₄]
      let sgns : Fin 12 → ℤ := ![1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1]
      have h12 := hphi_lin 12 xs sgns (by decide)
        (fun i => by dsimp only [xs]; fin_cases i <;> assumption)
        (fun i => by dsimp only [sgns]; fin_cases i <;> norm_num)
      have h4a := hphi_lin 4 ![a₁, a₂, a₃, a₄] ![1, 1, -1, -1] (by decide)
        (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> norm_num)
      have h4b := hphi_lin 4 ![b₁, b₂, b₃, b₄] ![1, 1, -1, -1] (by decide)
        (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> norm_num)
      have h4c := hphi_lin 4 ![c₁, c₂, c₃, c₄] ![1, 1, -1, -1] (by decide)
        (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> norm_num)
      have hsum12 : ∑ i : Fin 12, (sgns i : ZMod p) * xs i = diff := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, xs, sgns, Matrix.cons_val_zero,
          Matrix.cons_val_succ, Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero]
        dsimp only [diff]; ring
      have hsum4a : ∑ i : Fin 4, ((![1, 1, -1, -1] i : ℤ) : ZMod p) * ![a₁, a₂, a₃, a₄] i = a₁ + a₂ - a₃ - a₄ := by
        simp [Fin.sum_univ_four]; ring
      have hsum4b : ∑ i : Fin 4, ((![1, 1, -1, -1] i : ℤ) : ZMod p) * ![b₁, b₂, b₃, b₄] i = b₁ + b₂ - b₃ - b₄ := by
        simp [Fin.sum_univ_four]; ring
      have hsum4c : ∑ i : Fin 4, ((![1, 1, -1, -1] i : ℤ) : ZMod p) * ![c₁, c₂, c₃, c₄] i = c₁ + c₂ - c₃ - c₄ := by
        simp [Fin.sum_univ_four]; ring
      rw [hsum12] at h12
      rw [hsum4a] at h4a; rw [hsum4b] at h4b; rw [hsum4c] at h4c
      rw [h12]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, xs, sgns, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero]
      simp [Fin.sum_univ_four] at h4a h4b h4c
      linear_combination h4a.symm + h4b.symm - h4c.symm + heq
    have hdvd : (q : ℤ) ∣ centeredRep p (lam * diff) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hphi_diff
    by_contra hne
    exact hnodiv diff hdiff_in (sub_ne_zero.mpr hne) hdvd
  -- Pull back generators m i to u i in 2•B₀ - 2•B₀ (setting u i = 0 when L i = 0)
  have hu_ex : ∀ i : Fin d₀, ∃ u : ZMod p, u ∈ 2 • B₀ - 2 • B₀ ∧ (1 ≤ L i → φ u = m i) := by
    intro i
    by_cases hLi : 1 ≤ L i
    · have hm_in : m i ∈ 2 • A' - 2 • A' := by
        refine hS_bog (m i) fun ξ hξ => ?_
        have hb := hbohr (Pi.single i 1) (fun j => by
          by_cases hj : j = i
          · subst hj; simp; exact_mod_cast hLi
          · simp [Pi.single_eq_of_ne hj]) ξ hξ
        have hsum : ∑ j : Fin d₀, (((Pi.single i (1 : ℤ) : Fin d₀ → ℤ) j : ℤ) : ZMod q) * m j = m i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rwa [hsum] at hb
      obtain ⟨u, hu, hphi_u⟩ := hlift_22 (m i) hm_in
      exact ⟨u, hu, fun _ => hphi_u⟩
    · refine ⟨0, ?_, fun h => absurd h hLi⟩
      have h0B : (0 : ZMod p) ∈ B₀ := Finset.mem_image.mpr ⟨a₀, ha₀, sub_self a₀⟩
      have h02 : (0 : ZMod p) ∈ 2 • B₀ := by
        rw [two_nsmul]; simpa using Finset.add_mem_add h0B h0B
      simpa using Finset.sub_mem_sub h02 h02
  choose u hu_mem hu_phi using hu_ex
  -- Show every ∑ c_i • u_i (|c_i| <= L_i) lies in 2•B₀ - 2•B₀ and maps via φ to ∑ c_i • m_i
  have hQ_pull : ∀ (c : Fin d₀ → ℤ), (∀ i, |c i| ≤ (L i : ℤ)) →
      (∑ i, (c i : ZMod p) * u i) ∈ 2 • B₀ - 2 • B₀ ∧
      φ (∑ i, (c i : ZMod p) * u i) = ∑ i, (c i : ZMod q) * m i := by
    intro c hc
    -- Induction on ∑ (c i).natAbs
    suffices h : ∀ (s : ℕ) (c : Fin d₀ → ℤ), (∑ i : Fin d₀, (c i).natAbs) = s →
        (∀ i, |c i| ≤ (L i : ℤ)) →
        (∑ i, (c i : ZMod p) * u i) ∈ 2 • B₀ - 2 • B₀ ∧
        φ (∑ i, (c i : ZMod p) * u i) = ∑ i, (c i : ZMod q) * m i from
      h (∑ i, (c i).natAbs) c rfl hc
    intro s
    induction s with
    | zero =>
      intro c hs _
      have hc0 : ∀ i, c i = 0 := fun i => by
        have := Finset.sum_eq_zero_iff.mp hs i (Finset.mem_univ i)
        exact Int.natAbs_eq_zero.mp this
      have hsum0 : ∑ i : Fin d₀, (c i : ZMod p) * u i = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hc0 i, Int.cast_zero, zero_mul]
      have hsum0' : ∑ i : Fin d₀, (c i : ZMod q) * m i = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hc0 i, Int.cast_zero, zero_mul]
      rw [hsum0, hsum0']
      have h0B : (0 : ZMod p) ∈ B₀ := Finset.mem_image.mpr ⟨a₀, ha₀, sub_self a₀⟩
      have h02 : (0 : ZMod p) ∈ 2 • B₀ := by rw [two_nsmul]; simpa using Finset.add_mem_add h0B h0B
      exact ⟨by simpa using Finset.sub_mem_sub h02 h02, by simp [φ, centeredRep_zero]⟩
    | succ s ih =>
      intro c hs hc
      have hex_nz : ∃ i₀ : Fin d₀, c i₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ i : Fin d₀, (c i).natAbs = 0 := Finset.sum_eq_zero fun i _ => by rw [hall i]; rfl
        omega
      obtain ⟨i₀, hi₀⟩ := hex_nz
      have hLi₀ : 1 ≤ L i₀ := by
        have := hc i₀; have := Int.one_le_abs hi₀; omega
      let sgn : ℤ := if 0 < c i₀ then 1 else -1
      let c' : Fin d₀ → ℤ := Function.update c i₀ (c i₀ - sgn)
      have hc'_sum : ∑ i : Fin d₀, (c' i).natAbs = s := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hs ⊢
        have hrest : ∑ i ∈ Finset.univ.erase i₀, (c' i).natAbs =
            ∑ i ∈ Finset.univ.erase i₀, (c i).natAbs :=
          Finset.sum_congr rfl fun i hi => by simp [c', (Finset.mem_erase.mp hi).1]
        rw [hrest]
        have hstep : (c' i₀).natAbs + 1 = (c i₀).natAbs := by
          simp only [c', Function.update_self, sgn]
          split_ifs with hpos <;> omega
        omega
      have hc'_le : ∀ i, |c' i| ≤ (L i : ℤ) := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          have h1 := hc i
          simp only [c', Function.update_self, sgn]
          split_ifs with hpos <;> simp only [abs_le] at h1 ⊢ <;> omega
        · simp [c', hi, hc i]
      obtain ⟨hprev_mem, hprev_phi⟩ := ih c' hc'_sum hc'_le
      have hw_in : (∑ i, (c i : ZMod q) * m i) ∈ 2 • A' - 2 • A' :=
        hS_bog _ (hbohr c hc)
      obtain ⟨z_new, hz_new_mem, hz_new_phi⟩ := hlift_22 _ hw_in
      have hstep_mem : (sgn : ZMod p) * u i₀ ∈ 2 • B₀ - 2 • B₀ := by
        dsimp only [sgn]
        split_ifs
        · simpa using hu_mem i₀
        · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
          rcases Finset.mem_sub.mp (hu_mem i₀) with ⟨x₁, hx₁, x₂, hx₂, hux⟩
          have : -(u i₀) = x₂ - x₁ := by rw [← hux]; ring
          rw [this]; exact Finset.sub_mem_sub hx₂ hx₁
      have hstep_phi : φ ((sgn : ZMod p) * u i₀) = (sgn : ZMod q) * m i₀ := by
        dsimp only [sgn]
        split_ifs
        · simpa using hu_phi i₀ hLi₀
        · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
          have h0B : (0 : ZMod p) ∈ B₀ := Finset.mem_image.mpr ⟨a₀, ha₀, sub_self a₀⟩
          have h02 : (0 : ZMod p) ∈ 2 • B₀ := by rw [two_nsmul]; simpa using Finset.add_mem_add h0B h0B
          have h0_22 : (0 : ZMod p) ∈ 2 • B₀ - 2 • B₀ := by simpa using Finset.sub_mem_sub h02 h02
          have hneg_u : -u i₀ ∈ 2 • B₀ - 2 • B₀ := by
            rcases Finset.mem_sub.mp (hu_mem i₀) with ⟨x₁, hx₁, x₂, hx₂, hux⟩
            have : -u i₀ = x₂ - x₁ := by rw [← hux]; ring
            rw [this]; exact Finset.sub_mem_sub hx₂ hx₁
          have hsum_phi : φ (u i₀) + φ (-u i₀) = 0 := by
            rcases Finset.mem_sub.mp (hu_mem i₀) with ⟨x₁, hx₁, x₂, hx₂, hux⟩
            rw [two_nsmul] at hx₁ hx₂
            rcases Finset.mem_add.mp hx₁ with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
            rcases Finset.mem_add.mp hx₂ with ⟨b₃, hb₃, b₄, hb₄, rfl⟩
            have hlin1 := hphi_lin 4 ![b₁, b₂, b₃, b₄] ![1, 1, -1, -1] (by decide)
              (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> norm_num)
            have hlin2 := hphi_lin 4 ![b₁, b₂, b₃, b₄] ![-1, -1, 1, 1] (by decide)
              (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> norm_num)
            simp [Fin.sum_univ_four] at hlin1 hlin2
            have he1 : u i₀ = b₁ + b₂ + -b₃ + -b₄ := by rw [← hux]; ring
            have he2 : -u i₀ = -b₁ + -b₂ + b₃ + b₄ := by rw [← hux]; ring
            have hstep1 : φ (u i₀) = φ (b₁ + b₂ + -b₃ + -b₄) := congrArg φ he1
            have hstep2 : φ (-u i₀) = φ (-b₁ + -b₂ + b₃ + b₄) := congrArg φ he2
            rw [hstep1, hstep2, hlin1, hlin2]; ring
          rw [hu_phi i₀ hLi₀] at hsum_phi
          exact eq_neg_of_add_eq_zero_right hsum_phi
      have hphi_eq : φ (∑ i, (c' i : ZMod p) * u i) + φ ((sgn : ZMod p) * u i₀) = φ z_new := by
        rw [hprev_phi, hstep_phi, hz_new_phi]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, (c' i : ZMod q) * m i =
            ∑ i ∈ Finset.univ.erase i₀, (c i : ZMod q) * m i :=
          Finset.sum_congr rfl fun i hi => by simp [c', (Finset.mem_erase.mp hi).1]
        rw [hrest]
        simp only [c', Function.update_self, Int.cast_sub]; ring
      have hsum_eq := hphi_add_22 _ hprev_mem _ hstep_mem _ hz_new_mem hphi_eq
      have hcomb_eq : (∑ i, (c' i : ZMod p) * u i) + (sgn : ZMod p) * u i₀ =
          ∑ i, (c i : ZMod p) * u i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, (c' i : ZMod p) * u i =
            ∑ i ∈ Finset.univ.erase i₀, (c i : ZMod p) * u i :=
          Finset.sum_congr rfl fun i hi => by simp [c', (Finset.mem_erase.mp hi).1]
        rw [hrest]
        simp only [c', Function.update_self, Int.cast_sub]; ring
      rw [← hcomb_eq, hsum_eq]
      exact ⟨hz_new_mem, hz_new_phi⟩
  -- Define Q_p = image of Box_L under c |-> ∑ c_i * u_i
  let Box_L : Finset (Fin d₀ → ℤ) := Fintype.piFinset fun i => Finset.Icc (-(L i : ℤ)) (L i : ℤ)
  let Q_p : Finset (ZMod p) := Box_L.image (fun c => ∑ i, (c i : ZMod p) * u i)
  have hQ_p_sub : Q_p ⊆ 2 • A - 2 • A := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨c, hc, rfl⟩
    have hc_le : ∀ i, |c i| ≤ (L i : ℤ) := fun i => abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hc i))
    have hmem22 := (hQ_pull c hc_le).1
    rcases Finset.mem_sub.mp hmem22 with ⟨x₁, hx₁, x₂, hx₂, hxeq⟩
    rw [← hxeq]
    rw [two_nsmul] at hx₁ hx₂
    rcases Finset.mem_add.mp hx₁ with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    rcases Finset.mem_add.mp hx₂ with ⟨b₃, hb₃, b₄, hb₄, rfl⟩
    rcases Finset.mem_image.mp hb₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨a₂, ha₂, rfl⟩
    rcases Finset.mem_image.mp hb₃ with ⟨a₃, ha₃, rfl⟩
    rcases Finset.mem_image.mp hb₄ with ⟨a₄, ha₄, rfl⟩
    have heq : (a₁ - a₀ + (a₂ - a₀)) - (a₃ - a₀ + (a₄ - a₀)) = (a₁ + a₂) - (a₃ + a₄) := by ring
    rw [heq]
    exact Finset.sub_mem_sub (by rw [two_nsmul]; exact Finset.add_mem_add (hA₁_sub ha₁) (hA₁_sub ha₂))
      (by rw [two_nsmul]; exact Finset.add_mem_add (hA₁_sub ha₃) (hA₁_sub ha₄))
  have hQ_p_card : (Q_p.card : ℝ) = ∏ i : Fin d₀, (2 * (L i : ℝ) + 1) := by
    have hinj_p : Set.InjOn (fun c : Fin d₀ → ℤ => ∑ i, (c i : ZMod p) * u i) (Box_L : Set (Fin d₀ → ℤ)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have h1 : ∀ i, |c₁ i| ≤ (L i : ℤ) := fun i => abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hc₁ i))
      have h2 : ∀ i, |c₂ i| ≤ (L i : ℤ) := fun i => abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hc₂ i))
      apply hinj_Q h1 h2
      dsimp only at heq ⊢
      rw [← (hQ_pull c₁ h1).2, ← (hQ_pull c₂ h2).2, heq]
    rw [Finset.card_image_of_injOn hinj_p, Fintype.card_piFinset, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Int.card_Icc]
    have : (L i : ℤ) + 1 - -(L i : ℤ) = (2 * L i + 1 : ℕ) := by push_cast; ring
    rw [this, Int.toNat_natCast]; push_cast; ring
  have hQ_p_ne : Q_p.Nonempty := by
    refine ⟨0, Finset.mem_image.mpr ⟨0, Fintype.mem_piFinset.mpr fun i => by simp, by simp⟩⟩
  -- Ruzsa covering: A + Q_p ⊆ 3 • A - 2 • A => |A + Q_p| <= K^5 * |A| <= R_cov * |Q_p|
  set R_cov : ℝ := K ^ 5 * (8 * (D0_bd : ℝ)) ^ D0_bd * (2 : ℝ) ^ (D0_bd ^ 2)
  have hcov_ineq : ((A + Q_p).card : ℝ) ≤ R_cov * (Q_p.card : ℝ) := by
    have hsub32 : A + Q_p ⊆ 3 • A - 2 • A := by
      intro x hx
      rcases Finset.mem_add.mp hx with ⟨a, ha, y, hy, rfl⟩
      rcases Finset.mem_sub.mp (hQ_p_sub hy) with ⟨u, hu, v, hv, rfl⟩
      have heq : a + (u - v) = (a + u) - v := by ring
      rw [heq]
      refine Finset.sub_mem_sub ?_ hv
      rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul]
      exact Finset.add_mem_add ha hu
    have h32 : ((A + Q_p).card : ℝ) ≤ K ^ 5 * (A.card : ℝ) :=
      le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub32))
        (by simpa using pluennecke_nsmul_sub_bound hA hK 3 2)
    have hA_le_q : (A.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hA_le_q_nat
    have hden_le : (8 * ((max 1 S.card : ℕ) : ℝ)) ^ (max 1 S.card) *
        (2 : ℝ) ^ ((max 1 S.card) * ((max 1 S.card) - 1) / 2) ≤
        (8 * (D0_bd : ℝ)) ^ D0_bd * (2 : ℝ) ^ (D0_bd ^ 2) := by
      have h1 : (8 * ((max 1 S.card : ℕ) : ℝ)) ^ (max 1 S.card) ≤ (8 * (D0_bd : ℝ)) ^ D0_bd := by
        have hbase : 8 * ((max 1 S.card : ℕ) : ℝ) ≤ 8 * (D0_bd : ℝ) := by
          have : ((max 1 S.card : ℕ) : ℝ) ≤ (D0_bd : ℝ) := by exact_mod_cast hmax_le_bd
          linarith
        have hge1 : (1 : ℝ) ≤ 8 * (D0_bd : ℝ) := by
          have : 1 ≤ D0_bd := by dsimp only [D0_bd]; omega
          have : (1 : ℝ) ≤ (D0_bd : ℝ) := by exact_mod_cast this
          linarith
        exact le_trans (pow_le_pow_left₀ (by positivity) hbase _) (pow_le_pow_right₀ hge1 hmax_le_bd)
      have h2 : (2 : ℝ) ^ ((max 1 S.card) * ((max 1 S.card) - 1) / 2) ≤ (2 : ℝ) ^ (D0_bd ^ 2) := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        have hle1 : (max 1 S.card) * ((max 1 S.card) - 1) / 2 ≤ (max 1 S.card) * (max 1 S.card) :=
          le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
        have hle2 : (max 1 S.card) * (max 1 S.card) ≤ D0_bd * D0_bd :=
          Nat.mul_le_mul hmax_le_bd hmax_le_bd
        simpa [sq] using le_trans hle1 hle2
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hQ_ge : (A.card : ℝ) / ((8 * (D0_bd : ℝ)) ^ D0_bd * (2 : ℝ) ^ (D0_bd ^ 2)) ≤ (Q_p.card : ℝ) := by
      rw [hQ_p_card]
      refine le_trans ?_ hQ_size
      have hpos1 : 0 < (8 * ((max 1 S.card : ℕ) : ℝ)) ^ (max 1 S.card) *
          (2 : ℝ) ^ ((max 1 S.card) * ((max 1 S.card) - 1) / 2) := by
        have : 1 ≤ max 1 S.card := le_max_left 1 _
        have : (0 : ℝ) < ((max 1 S.card : ℕ) : ℝ) := by exact_mod_cast this
        positivity
      have hpos2 : 0 < (8 * (D0_bd : ℝ)) ^ D0_bd * (2 : ℝ) ^ (D0_bd ^ 2) := by
        have : 1 ≤ D0_bd := by dsimp only [D0_bd]; omega
        have : (0 : ℝ) < (D0_bd : ℝ) := by exact_mod_cast this
        positivity
      exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos1 hden_le)
        (div_le_div_of_nonneg_right hA_le_q hpos1.le)
    have hpos2 : 0 < (8 * (D0_bd : ℝ)) ^ D0_bd * (2 : ℝ) ^ (D0_bd ^ 2) := by
      have : 1 ≤ D0_bd := by dsimp only [D0_bd]; omega
      have : (0 : ℝ) < (D0_bd : ℝ) := by exact_mod_cast this
      positivity
    have hA_le_prod : (A.card : ℝ) ≤ ((8 * (D0_bd : ℝ)) ^ D0_bd * (2 : ℝ) ^ (D0_bd ^ 2)) * (Q_p.card : ℝ) := by
      have h1 := (div_le_iff₀ hpos2).mp hQ_ge
      linarith
    calc ((A + Q_p).card : ℝ)
        ≤ K ^ 5 * (A.card : ℝ) := h32
      _ ≤ K ^ 5 * (((8 * (D0_bd : ℝ)) ^ D0_bd * (2 : ℝ) ^ (D0_bd ^ 2)) * (Q_p.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hA_le_prod (by positivity)
      _ = R_cov * (Q_p.card : ℝ) := by dsimp only [R_cov]; ring
  obtain ⟨X, hXA, hX_card, hA_cov⟩ := Finset.ruzsa_covering_add hQ_p_ne hcov_ineq
  have hX_nat : X.card ≤ Nat.ceil R_cov := by
    exact_mod_cast le_trans hX_card (Nat.le_ceil R_cov)
  let eX : Fin X.card ≃ X := (Fintype.equivFinOfCardEq (by simp)).symm
  let N_all : Fin (d₀ + X.card) → ℕ := fun i =>
    Fin.addCases (fun j => 2 * L j) (fun _ => 1) i
  let v_all : Fin (d₀ + X.card) → ZMod p := fun i =>
    Fin.addCases u (fun k => (eX k).val) i
  refine ⟨d₀ + X.card, N_all, v_all, by dsimp only [D0_bd, R_cov] at hd₀_le_bd hX_nat ⊢; omega, ?_, ?_⟩
  · -- A ⊆ symProg N_all v_all
    intro a ha
    have hmem := hA_cov ha
    rcases Finset.mem_add.mp hmem with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_sub.mp hy with ⟨q₁, hq₁, q₂, hq₂, rfl⟩
    rcases Finset.mem_image.mp hq₁ with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨c₂, hc₂, rfl⟩
    let k₀ : Fin X.card := eX.symm ⟨x, hx⟩
    let c_all : Fin (d₀ + X.card) → ℤ := fun i =>
      Fin.addCases (fun j => c₁ j - c₂ j) (fun k => if k = k₀ then 1 else 0) i
    refine ⟨c_all, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun k => ?_) i
      · simp only [c_all, N_all, Fin.addCases_left]
        have h1 : |c₁ j| ≤ (L j : ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hc₁ j))
        have h2 : |c₂ j| ≤ (L j : ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hc₂ j))
        have htri := abs_sub (c₁ j) (c₂ j)
        push_cast; linarith
      · simp only [c_all, N_all, Fin.addCases_right]
        split_ifs <;> norm_num
    · rw [Fin.sum_univ_add]
      have hleft : ∑ j : Fin d₀, (c_all (Fin.castAdd X.card j) : ZMod p) * v_all (Fin.castAdd X.card j) =
          (∑ j : Fin d₀, (c₁ j : ZMod p) * u j) - ∑ j : Fin d₀, (c₂ j : ZMod p) * u j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [c_all, v_all, Fin.addCases_left, Int.cast_sub]; ring
      have hright : ∑ k : Fin X.card, (c_all (Fin.natAdd d₀ k) : ZMod p) * v_all (Fin.natAdd d₀ k) = x := by
        rw [Finset.sum_eq_single k₀]
        · simp [c_all, v_all, k₀]
        · intro k _ hk; simp [c_all, hk]
        · intro hk; exact absurd (Finset.mem_univ k₀) hk
      rw [hleft, hright]; ring
  · -- Box size bound: ∏ (2 * N_all i + 1) <= 3^(ceil R_cov) * 2^D0_bd * (K^4 * |A|)
    rw [Fin.prod_univ_add]
    have hright : ∏ k : Fin X.card, (2 * (N_all (Fin.natAdd d₀ k) : ℝ) + 1) ≤ (3 : ℝ) ^ Nat.ceil R_cov := by
      have h1 : ∏ k : Fin X.card, (2 * (N_all (Fin.natAdd d₀ k) : ℝ) + 1) = (3 : ℝ) ^ X.card := by
        have hterm : ∀ k : Fin X.card, (2 * (N_all (Fin.natAdd d₀ k) : ℝ) + 1) = 3 := fun k => by
          simp [N_all]; norm_num
        simp [hterm]
      rw [h1]
      exact pow_le_pow_right₀ (by norm_num) hX_nat
    have hleft : ∏ j : Fin d₀, (2 * (N_all (Fin.castAdd X.card j) : ℝ) + 1) ≤
        (2 : ℝ) ^ D0_bd * (K ^ 4 * (A.card : ℝ)) := by
      have h1 : ∏ j : Fin d₀, (2 * (N_all (Fin.castAdd X.card j) : ℝ) + 1) ≤
          (2 : ℝ) ^ d₀ * ∏ j : Fin d₀, (2 * (L j : ℝ) + 1) := by
        calc ∏ j : Fin d₀, (2 * (N_all (Fin.castAdd X.card j) : ℝ) + 1)
            ≤ ∏ j : Fin d₀, (2 * (2 * (L j : ℝ) + 1)) := by
              refine finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => by positivity) fun j _ => ?_
              simp only [N_all, Fin.addCases_left, Nat.cast_mul, Nat.cast_ofNat]
              linarith
          _ = (2 : ℝ) ^ d₀ * ∏ j : Fin d₀, (2 * (L j : ℝ) + 1) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hQ_le_22 : (Q_p.card : ℝ) ≤ K ^ 4 * (A.card : ℝ) :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card hQ_p_sub))
          (by simpa using pluennecke_nsmul_sub_bound hA hK 2 2)
      rw [← hQ_p_card] at h1
      calc _ ≤ (2 : ℝ) ^ d₀ * (K ^ 4 * (A.card : ℝ)) :=
            le_trans h1 (mul_le_mul_of_nonneg_left hQ_le_22 (by positivity))
        _ ≤ (2 : ℝ) ^ D0_bd * (K ^ 4 * (A.card : ℝ)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd₀_le_bd) (by positivity)
    calc (∏ j : Fin d₀, (2 * (N_all (Fin.castAdd X.card j) : ℝ) + 1)) *
          (∏ k : Fin X.card, (2 * (N_all (Fin.natAdd d₀ k) : ℝ) + 1))
        ≤ ((2 : ℝ) ^ D0_bd * (K ^ 4 * (A.card : ℝ))) * (3 : ℝ) ^ Nat.ceil R_cov :=
          mul_le_mul hleft hright (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
      _ = (3 : ℝ) ^ Nat.ceil R_cov * (2 : ℝ) ^ D0_bd * (K ^ 4 * (A.card : ℝ)) := by ring


/- ============================================================
   Part 4: Box-Size 2-Properization of GAPs in ZMod p
   ============================================================ -/

lemma unimodular_inv {m : ℕ} {U : Matrix (Fin m) (Fin m) ℤ} (hU : |U.det| = 1) :
    ∃ Uinv : Matrix (Fin m) (Fin m) ℤ, Uinv * U = 1 ∧ U * Uinv = 1 := by
  have hsq : U.det * U.det = 1 := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hU with h | h <;> simp [h]
  refine ⟨U.det • U.adjugate, ?_, ?_⟩
  · rw [smul_mul_assoc, Matrix.adjugate_mul, smul_smul, hsq, one_smul]
  · rw [mul_smul_comm, Matrix.mul_adjugate, smul_smul, hsq, one_smul]

lemma exists_primitive_div {m : ℕ} (a : Fin (m + 1) → ℤ) (ha : a ≠ 0) :
    ∃ (g : ℕ) (a' : Fin (m + 1) → ℤ),
      1 ≤ g ∧ a' ≠ 0 ∧ (∀ j, a j = (g : ℤ) * a' j) ∧
      (∀ j, |a' j| ≤ |a j|) ∧ (∃ j₀, (g : ℤ) ≤ |a j₀|) ∧
      (∀ d : ℤ, (∀ j, d ∣ a' j) → |d| = 1) := by
  have hex : ∃ j₀ : Fin (m + 1), a j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact ha (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  let g : ℕ := Finset.univ.gcd (fun j : Fin (m + 1) => (a j).natAbs)
  have hg_dvd_nat : ∀ j : Fin (m + 1), g ∣ (a j).natAbs :=
    fun j => Finset.gcd_dvd (Finset.mem_univ j)
  have hg_pos : 1 ≤ g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have hd := hg_dvd_nat j₀
    rw [hg0, zero_dvd_iff] at hd
    exact hj₀ (Int.natAbs_eq_zero.mp hd)
  have hg_le : (g : ℤ) ≤ |a j₀| := by
    have hnat : g ≤ (a j₀).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hj₀) (hg_dvd_nat j₀)
    rw [← Int.natCast_natAbs]
    exact_mod_cast hnat
  have hg_dvd : ∀ j : Fin (m + 1), (g : ℤ) ∣ a j := fun j => Int.natCast_dvd.mpr (hg_dvd_nat j)
  let a' : Fin (m + 1) → ℤ := fun j => a j / (g : ℤ)
  have hmul : ∀ j, a j = (g : ℤ) * a' j := fun j => (Int.mul_ediv_cancel' (hg_dvd j)).symm
  have ha'_ne : a' ≠ 0 := by
    intro h0
    have := hmul j₀
    rw [h0, Pi.zero_apply, mul_zero] at this
    exact hj₀ this
  have habs_le : ∀ j, |a' j| ≤ |a j| := by
    intro j
    rw [hmul j, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (g : ℤ))]
    have h1 : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg_pos
    nlinarith [abs_nonneg (a' j)]
  have hprim : ∀ d : ℤ, (∀ j, d ∣ a' j) → |d| = 1 := by
    intro d hd
    have hgd : g * d.natAbs ∣ g := by
      refine Finset.dvd_gcd fun j _ => ?_
      have h1 : d.natAbs ∣ (a' j).natAbs := Int.natAbs_dvd_natAbs.mpr (hd j)
      have h2 : (a j).natAbs = g * (a' j).natAbs := by
        rw [hmul j, Int.natAbs_mul, Int.natAbs_natCast]
      rw [h2]
      exact Nat.mul_dvd_mul_left g h1
    have hd1 : d.natAbs ∣ 1 := by
      have h' : g * d.natAbs ∣ g * 1 := by simpa using hgd
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < g)).mp h'
    have hdn : d.natAbs = 1 := Nat.dvd_one.mp hd1
    rw [← Int.natCast_natAbs, hdn]; rfl
  exact ⟨g, a', hg_pos, ha'_ne, hmul, habs_le, ⟨j₀, hg_le⟩, hprim⟩

noncomputable def propStepFactor (m : ℕ) : ℝ :=
  4 * ((m + 1 : ℕ) : ℝ) *
    (2 * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m * (m - 1) / 2) + (2 : ℝ) ^ m) ^ m

lemma one_le_propStepFactor (m : ℕ) : 1 ≤ propStepFactor m := by
  unfold propStepFactor
  have h1 : (1 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    linarith
  have h2 : (1 : ℝ) ≤ (2 * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m * (m - 1) / 2) + (2 : ℝ) ^ m) ^ m := by
    refine one_le_pow₀ ?_
    have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m * (m - 1) / 2) := by positivity
    linarith
  nlinarith

noncomputable def properFactor : ℕ → ℝ
  | 0 => 1
  | m + 1 => propStepFactor m * properFactor m

lemma one_le_properFactor : ∀ d : ℕ, 1 ≤ properFactor d
  | 0 => le_refl 1
  | m + 1 => by
    unfold properFactor
    have h1 := one_le_propStepFactor m
    have h2 := one_le_properFactor m
    nlinarith

lemma finset_one_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact one_le_mul_of_one_le_of_one_le (hf x (Finset.mem_insert_self x s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma properize_gap {p : ℕ} [Fact p.Prime] :
    ∀ (d : ℕ) (N : Fin d → ℕ) (v : Fin d → ZMod p),
      4 * properFactor d * (∏ j : Fin d, (2 * (N j : ℝ) + 1)) < (p : ℝ) →
      ∃ (r : ℕ) (M : Fin r → ℕ) (w : Fin r → ZMod p),
        r ≤ d ∧
        (∀ c : Fin d → ℤ, (∀ j, |c j| ≤ (N j : ℤ)) →
          ∃ y : Fin r → ℤ, (∀ i, |y i| ≤ (M i : ℤ)) ∧
            ∑ j, (c j : ZMod p) * v j = ∑ i, (y i : ZMod p) * w i) ∧
        (∀ y₁ y₂ : Fin r → ℤ, (∀ i, |y₁ i| ≤ 2 * (M i : ℤ)) → (∀ i, |y₂ i| ≤ 2 * (M i : ℤ)) →
          ∑ i, (y₁ i : ZMod p) * w i = ∑ i, (y₂ i : ZMod p) * w i → y₁ = y₂) ∧
        (∏ i : Fin r, (2 * (M i : ℝ) + 1)) ≤
          properFactor d * (∏ j : Fin d, (2 * (N j : ℝ) + 1))
  | 0, N, v, _ => by
    refine ⟨0, N, v, le_refl 0, fun c _ => ⟨c, fun i => Fin.elim0 i, rfl⟩,
      fun y₁ y₂ _ _ _ => funext fun i => Fin.elim0 i, by simp [properFactor]⟩
  | m + 1, N, v, hp_big => by
    by_cases hprop : ∀ y₁ y₂ : Fin (m + 1) → ℤ,
        (∀ j, |y₁ j| ≤ 2 * (N j : ℤ)) → (∀ j, |y₂ j| ≤ 2 * (N j : ℤ)) →
        ∑ j, (y₁ j : ZMod p) * v j = ∑ j, (y₂ j : ZMod p) * v j → y₁ = y₂
    · refine ⟨m + 1, N, v, le_refl _, fun c hc => ⟨c, hc, rfl⟩, hprop, ?_⟩
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity)
        (one_le_properFactor (m + 1))
    · push Not at hprop
      obtain ⟨c₁, c₂, hc₁, hc₂, heq_sum, hne_c⟩ := hprop
      let a : Fin (m + 1) → ℤ := fun j => c₁ j - c₂ j
      have ha_ne : a ≠ 0 := by
        intro h0; apply hne_c; funext j
        have := congrFun h0 j; dsimp only [a, Pi.zero_apply] at this; omega
      have ha_le : ∀ j, |a j| ≤ 4 * (N j : ℤ) := by
        intro j
        have h1 := hc₁ j; have h2 := hc₂ j
        have htri := abs_sub (c₁ j) (c₂ j)
        dsimp only [a]; linarith
      have ha_rel : ∑ j : Fin (m + 1), (a j : ZMod p) * v j = 0 := by
        have hsub : ∑ j : Fin (m + 1), (a j : ZMod p) * v j =
            (∑ j : Fin (m + 1), (c₁ j : ZMod p) * v j) - ∑ j : Fin (m + 1), (c₂ j : ZMod p) * v j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by dsimp only [a]; push_cast; ring
        rw [hsub, heq_sum, sub_self]
      obtain ⟨g, a', hg_pos, ha'_ne, ha_eq, ha'_le, ⟨j_g, hg_le⟩, ha'_prim⟩ :=
        exists_primitive_div a ha_ne
      have ha'_le4 : ∀ j, |a' j| ≤ 4 * (N j : ℤ) := fun j => le_trans (ha'_le j) (ha_le j)
      have hg_lt_p : g < p := by
        have hNj_le_prod : 2 * (N j_g : ℝ) + 1 ≤ ∏ j : Fin (m + 1), (2 * (N j : ℝ) + 1) := by
          have h1 : (2 * (N j_g : ℝ) + 1) * 1 ≤ (2 * (N j_g : ℝ) + 1) *
              ∏ j ∈ Finset.univ.erase j_g, (2 * (N j : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left
              (finset_one_le_prod_real _ _ fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) (N j)])
              (by positivity)
          rw [mul_one, Finset.mul_prod_erase Finset.univ (fun j : Fin (m + 1) => 2 * (N j : ℝ) + 1) (Finset.mem_univ j_g)] at h1
          exact h1
        have hpf : 1 ≤ properFactor (m + 1) := one_le_properFactor (m + 1)
        have hg_r : (g : ℝ) ≤ 4 * (N j_g : ℝ) := by
          have : (g : ℤ) ≤ 4 * (N j_g : ℤ) := le_trans hg_le (ha_le j_g)
          exact_mod_cast this
        have hp_r : (g : ℝ) < (p : ℝ) := by
          have h4N : 4 * (N j_g : ℝ) ≤ 4 * (2 * (N j_g : ℝ) + 1) := by linarith
          have hprod_nn : 0 ≤ ∏ j : Fin (m + 1), (2 * (N j : ℝ) + 1) :=
            Finset.prod_nonneg fun _ _ => by positivity
          nlinarith
        exact_mod_cast hp_r
      have ha'_rel : ∑ j : Fin (m + 1), (a' j : ZMod p) * v j = 0 := by
        have hg_ne : (g : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ g := (ZMod.natCast_eq_zero_iff g p).mp h0
          exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
        have hmul : (g : ZMod p) * ∑ j : Fin (m + 1), (a' j : ZMod p) * v j = 0 := by
          rw [Finset.mul_sum]
          have : ∑ j : Fin (m + 1), (g : ZMod p) * ((a' j : ZMod p) * v j) =
              ∑ j : Fin (m + 1), (a j : ZMod p) * v j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [ha_eq j, Int.cast_mul, Int.cast_natCast]; ring
          rw [this, ha_rel]
        exact (mul_eq_zero.mp hmul).resolve_left hg_ne
      obtain ⟨U, hU0, hUdet⟩ := exists_unimodular_first_row a' ha'_prim
      obtain ⟨Uinv, hUinv_mul, hU_mul_inv⟩ := unimodular_inv hUdet
      let u : Fin m → Fin (m + 1) → ℤ := fun k => U k.succ
      let T : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun x j => x j / ((N j : ℝ) + 1)
      let T_int : (Fin (m + 1) → ℤ) → (Fin (m + 1) → ℝ) := fun c => T (fun j => (c j : ℝ))
      let a_tilde : Fin (m + 1) → ℝ := T_int a'
      have ha_tilde_ne : a_tilde ≠ 0 := by
        intro h0
        apply ha'_ne
        funext j
        have hj := congrFun h0 j
        dsimp only [a_tilde, T_int, T, Pi.zero_apply] at hj
        have hden : ((N j : ℝ) + 1) ≠ 0 := by positivity
        have hreal : (a' j : ℝ) = 0 := (div_eq_zero_iff.mp hj).resolve_right hden
        exact_mod_cast hreal
      have ha_tilde_norm : vecNorm a_tilde ≤ 4 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        have hsq : vecNormSq a_tilde ≤ 16 * ((m + 1 : ℕ) : ℝ) := by
          unfold vecNormSq
          calc ∑ j : Fin (m + 1), (a_tilde j) ^ 2
              ≤ ∑ _j : Fin (m + 1), (16 : ℝ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have habs : |a_tilde j| ≤ 4 := by
                  dsimp only [a_tilde, T_int, T]
                  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N j : ℝ) + 1),
                    div_le_iff₀ (by positivity)]
                  have h1 : |(a' j : ℝ)| ≤ 4 * (N j : ℝ) := by exact_mod_cast ha'_le4 j
                  linarith
                have h2 : |a_tilde j| ^ 2 ≤ (4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
                rw [sq_abs] at h2; linarith
            _ = 16 * ((m + 1 : ℕ) : ℝ) := by simp [mul_comm]
        have hle : vecNorm a_tilde ^ 2 ≤ (4 * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 := by
          rw [vecNorm_sq, mul_pow, Real.sq_sqrt (by positivity)]; linarith
        exact le_of_sq_le_sq hle (by positivity)
      let b : Fin m → Fin (m + 1) → ℝ := fun k => orthProj a_tilde (T_int (u k))
      -- Compute gramDet b = 1 / ((vecNorm a_tilde)^2 * (∏ (N j + 1))^2)
      have hb_gd : gramDet b =
          1 / (vecNormSq a_tilde * (∏ j : Fin (m + 1), ((N j : ℝ) + 1)) ^ 2) := by
        have hcons := gramDet_cons_proj ha_tilde_ne (fun k => T_int (u k))
        -- Matrix of rows Fin.cons a_tilde (fun k => T_int (u k)) is U_real * diag(1/(N j + 1))
        let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal (fun j => 1 / ((N j : ℝ) + 1))
        let Ur : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := U.map Int.cast
        have hM_eq : Matrix.of (Fin.cons a_tilde (fun k => T_int (u k))) = Ur * D := by
          ext i j
          simp only [Matrix.of_apply, Matrix.mul_diagonal, Ur, D, Matrix.map_apply]
          cases i using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero, hU0, a_tilde, T_int, T]
            ring
          | succ k =>
            simp only [Fin.cons_succ, u, T_int, T]
            ring
        have hgd_sq : gramDet (Fin.cons a_tilde (fun k => T_int (u k))) =
            1 / (∏ j : Fin (m + 1), ((N j : ℝ) + 1)) ^ 2 := by
          rw [gramDet_square, hM_eq, Matrix.det_mul, Matrix.det_diagonal]
          have hUr_det : |Ur.det| = 1 := by
            have h1 : Ur.det = (U.det : ℝ) := by
              dsimp only [Ur]
              exact (RingHom.map_det (Int.castRingHom ℝ) U).symm
            rw [h1]
            exact_mod_cast hUdet
          have hUr_sq : Ur.det ^ 2 = 1 := by
            rw [← sq_abs, hUr_det, one_pow]
          rw [mul_pow, hUr_sq, one_mul, Finset.prod_div_distrib, Finset.prod_const_one, div_pow, one_pow]
        rw [hgd_sq] at hcons
        have hnsq_pos : 0 < vecNormSq a_tilde := (vecNormSq_pos_iff _).mpr ha_tilde_ne
        have hprod_pos : 0 < (∏ j : Fin (m + 1), ((N j : ℝ) + 1)) ^ 2 := by
          have : 0 < ∏ j : Fin (m + 1), ((N j : ℝ) + 1) := Finset.prod_pos fun j _ => by positivity
          positivity
        field_simp [hnsq_pos.ne', hprod_pos.ne'] at hcons ⊢
        linarith
      have hb_gd_pos : 0 < gramDet b := by
        rw [hb_gd]
        have h1 : 0 < vecNormSq a_tilde := (vecNormSq_pos_iff _).mpr ha_tilde_ne
        have h2 : 0 < ∏ j : Fin (m + 1), ((N j : ℝ) + 1) := Finset.prod_pos fun j _ => by positivity
        positivity
      have hb_li : LinearIndependent ℝ b := linearIndependent_of_gramDet_pos hb_gd_pos
      -- Build m linearly independent lattice vectors in span_Z(b) of norm <= 1
      have hex_j0 : ∃ j₀ : Fin (m + 1), a' j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact ha'_ne (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex_j0
      let v_span : Fin m → Fin (m + 1) → ℝ :=
        fun i => orthProj a_tilde (T_int (Pi.single (j₀.succAbove i) (1 : ℤ) : Fin (m + 1) → ℤ))
      have hv_span_prop : ∀ i : Fin m,
          (∃ c : Fin m → ℤ, v_span i = ∑ k, (c k : ℝ) • b k) ∧ vecNorm (v_span i) ≤ 1 := by
        intro i
        constructor
        · -- Express e_{j₀.succAbove i} = ∑ r, Uinv (j₀.succAbove i) r • U r
          let c_z : Fin m → ℤ := fun k => Uinv (j₀.succAbove i) k.succ
          refine ⟨c_z, ?_⟩
          have he_decomp : (Pi.single (j₀.succAbove i) (1 : ℤ) : Fin (m + 1) → ℤ) =
              fun x => Uinv (j₀.succAbove i) 0 * a' x + ∑ k : Fin m, c_z k * u k x := by
            funext x
            have hmul := congrFun (congrFun hUinv_mul (j₀.succAbove i)) x
            simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] at hmul
            rw [hU0] at hmul
            change (Pi.single (j₀.succAbove i) (1 : ℤ) : Fin (m + 1) → ℤ) x = _
            by_cases hx : x = j₀.succAbove i
            · subst hx
              simp only [↓reduceIte] at hmul
              rw [Pi.single_eq_same, ← hmul]
            · simp only [Ne.symm hx, ↓reduceIte] at hmul
              rw [Pi.single_eq_of_ne hx, ← hmul]
          have hT_decomp : T_int (Pi.single (j₀.succAbove i) (1 : ℤ) : Fin (m + 1) → ℤ) =
              (Uinv (j₀.succAbove i) 0 : ℝ) • a_tilde + ∑ k : Fin m, (c_z k : ℝ) • T_int (u k) := by
            funext x
            dsimp only [T_int, T, a_tilde]
            rw [he_decomp]
            simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Int.cast_add,
              Int.cast_mul, Int.cast_sum, add_div, Finset.sum_div]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun k _ => by ring
          dsimp only [v_span, b]
          rw [hT_decomp, orthProj_add, orthProj_smul, orthProj_self ha_tilde_ne, smul_zero, zero_add,
            orthProj_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [orthProj_smul]
        · refine le_trans (orthProj_norm_le ha_tilde_ne _) ?_
          have hsq : vecNormSq (T_int (Pi.single (j₀.succAbove i) (1 : ℤ) : Fin (m + 1) → ℤ)) ≤ 1 := by
            unfold vecNormSq
            rw [Finset.sum_eq_single (j₀.succAbove i)]
            · simp only [T_int, T, Pi.single_eq_same, Int.cast_one]
              have hle1 : 1 / ((N (j₀.succAbove i) : ℝ) + 1) ≤ 1 := by
                rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (N (j₀.succAbove i))]
              have hnn : 0 ≤ 1 / ((N (j₀.succAbove i) : ℝ) + 1) := by positivity
              nlinarith
            · intro j _ hne
              simp [T_int, T, Pi.single_eq_of_ne hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hle : vecNorm (T_int (Pi.single (j₀.succAbove i) (1 : ℤ) : Fin (m + 1) → ℤ)) ^ 2 ≤ 1 ^ 2 := by
            rw [vecNorm_sq]; linarith
          exact le_of_sq_le_sq hle (by norm_num)
      have hv_span_li : LinearIndependent ℝ v_span := by
        rw [Fintype.linearIndependent_iff]
        intro lam hsum
        have hproj0 : orthProj a_tilde (∑ i : Fin m, lam i • T_int (Pi.single (j₀.succAbove i) (1 : ℤ) : Fin (m + 1) → ℤ)) = 0 := by
          rw [orthProj_sum]
          convert hsum using 1
          refine Finset.sum_congr rfl fun i _ => by rw [orthProj_smul]
        set α : ℝ := dotProduct (∑ i : Fin m, lam i • T_int (Pi.single (j₀.succAbove i) (1 : ℤ) : Fin (m + 1) → ℤ)) a_tilde /
            vecNormSq a_tilde
        have heq_α : ∑ i : Fin m, lam i • T_int (Pi.single (j₀.succAbove i) (1 : ℤ) : Fin (m + 1) → ℤ) = α • a_tilde :=
          sub_eq_zero.mp hproj0
        have hα0 : α = 0 := by
          have hj0_eq := congrFun heq_α j₀
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, T_int, T] at hj0_eq
          have hlhs : ∑ i : Fin m, lam i * (((Pi.single (j₀.succAbove i) (1 : ℤ) : Fin (m + 1) → ℤ) j₀ : ℤ) : ℝ) /
              ((N j₀ : ℝ) + 1) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : j₀ ≠ j₀.succAbove i := (Fin.succAbove_ne j₀ i).symm
            simp [Pi.single_eq_of_ne hne]
          have hlhs' : ∑ i : Fin m, lam i * ((((Pi.single (j₀.succAbove i) (1 : ℤ) : Fin (m + 1) → ℤ) j₀ : ℤ) : ℝ) /
              ((N j₀ : ℝ) + 1)) = 0 := by
            convert hlhs using 1; refine Finset.sum_congr rfl fun i _ => by ring
          rw [hlhs'] at hj0_eq
          have hat_ne : a_tilde j₀ ≠ 0 := by
            dsimp only [a_tilde, T_int, T]
            exact div_ne_zero (by exact_mod_cast hj₀) (by positivity)
          exact (mul_eq_zero.mp hj0_eq.symm).resolve_right hat_ne
        rw [hα0, zero_smul] at heq_α
        intro i
        have hi_eq := congrFun heq_α (j₀.succAbove i)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, T_int, T] at hi_eq
        rw [Finset.sum_eq_single i] at hi_eq
        · simp only [Pi.single_eq_same, Int.cast_one] at hi_eq
          exact (mul_eq_zero.mp hi_eq).resolve_right (by positivity)
        · intro k _ hki
          have hne : j₀.succAbove i ≠ j₀.succAbove k := fun h => hki (Fin.succAbove_right_injective h).symm
          simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      obtain ⟨C, hCdet, hC_norm, hC_prod⟩ :=
        hermite_reduced_basis b hb_li (by norm_num : (0 : ℝ) ≤ 1) ⟨v_span, hv_span_prop, hv_span_li⟩
      obtain ⟨Cinv, hCinv_mul, _⟩ := unimodular_inv hCdet
      let g_vec : Fin m → Fin (m + 1) → ℝ := fun i => ∑ k : Fin m, (C i k : ℝ) • b k
      have hg_gd : gramDet g_vec = gramDet b := by
        have h1 := gramDet_mul_left (C.map (Int.cast : ℤ → ℝ)) b
        have hCr_det : (C.map (Int.cast : ℤ → ℝ)).det = (C.det : ℝ) :=
          (RingHom.map_det (Int.castRingHom ℝ) C).symm
        have hCsq : ((C.map (Int.cast : ℤ → ℝ)).det) ^ 2 = 1 := by
          rw [hCr_det, ← sq_abs]
          have : |(C.det : ℝ)| = 1 := by exact_mod_cast hCdet
          rw [this, one_pow]
        rw [hCsq, one_mul] at h1
        have hg_eq : (fun i => ∑ k : Fin m, (C.map (Int.cast : ℤ → ℝ)) i k • b k) = g_vec := rfl
        rw [hg_eq] at h1
        exact h1
      have hg_li : LinearIndependent ℝ g_vec :=
        linearIndependent_of_gramDet_pos (by rw [hg_gd]; exact hb_gd_pos)
      have hg_pos : ∀ i : Fin m, 0 < vecNorm (g_vec i) :=
        fun i => (vecNorm_pos_iff _).mpr (hg_li.ne_zero i)
      let H : ℝ := (2 : ℝ) ^ (m * (m - 1) / 2)
      have hH_prod : ∏ i : Fin m, vecNorm (g_vec i) ≤ H * Real.sqrt (gramDet g_vec) := by
        rw [hg_gd]; exact hC_prod
      let u_new : Fin m → Fin (m + 1) → ℤ := fun i j => ∑ k : Fin m, C i k * u k j
      let w : Fin m → ZMod p := fun i => ∑ j : Fin (m + 1), (u_new i j : ZMod p) * v j
      let M : Fin m → ℕ := fun i => Nat.floor (H * Real.sqrt ((m + 1 : ℕ) : ℝ) / vecNorm (g_vec i))
      -- Containment: every c in Box(N) maps to ∑ y_i * w_i with |y_i| <= M_i
      have hcontain : ∀ c : Fin (m + 1) → ℤ, (∀ j, |c j| ≤ (N j : ℤ)) →
          ∃ y : Fin m → ℤ, (∀ i, |y i| ≤ (M i : ℤ)) ∧
            ∑ j, (c j : ZMod p) * v j = ∑ i, (y i : ZMod p) * w i := by
        intro c hc
        let q : Fin (m + 1) → ℤ := fun r => ∑ j : Fin (m + 1), c j * Uinv j r
        let y : Fin m → ℤ := fun i => ∑ k : Fin m, q k.succ * Cinv k i
        have hc_decomp : ∀ j : Fin (m + 1), c j = q 0 * a' j + ∑ i : Fin m, y i * u_new i j := by
          intro j
          have h1 : c j = ∑ r : Fin (m + 1), q r * U r j := by
            dsimp only [q]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            calc c j = ∑ l : Fin (m + 1), c l * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) l j := by
                  rw [Finset.sum_eq_single j]
                  · simp
                  · intro l _ hlj; simp [Matrix.one_apply_ne hlj]
                  · intro h; exact absurd (Finset.mem_univ j) h
              _ = ∑ l : Fin (m + 1), c l * (Uinv * U) l j := by rw [hUinv_mul]
              _ = ∑ l : Fin (m + 1), ∑ r : Fin (m + 1), c l * Uinv l r * U r j := by
                  refine Finset.sum_congr rfl fun l _ => ?_
                  rw [Matrix.mul_apply, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r _ => by ring
          rw [h1, Fin.sum_univ_succ, hU0]
          congr 1
          have h2 : ∀ q_vec : Fin m → ℤ,
              ∑ k : Fin m, q_vec k * u k j = ∑ i : Fin m, (∑ k : Fin m, q_vec k * Cinv k i) * u_new i j := by
            intro q_vec
            calc ∑ k : Fin m, q_vec k * u k j
                = ∑ k : Fin m, ∑ k' : Fin m, q_vec k * ((Cinv * C) k k' * u k' j) := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [hCinv_mul, Finset.sum_eq_single k]
                  · simp
                  · intro k' _ hne; simp [Matrix.one_apply_ne (Ne.symm hne)]
                  · intro h; exact absurd (Finset.mem_univ k) h
              _ = ∑ k : Fin m, ∑ k' : Fin m, ∑ i : Fin m, q_vec k * Cinv k i * (C i k' * u k' j) := by
                  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
                  rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ i : Fin m, ∑ k : Fin m, ∑ k' : Fin m, q_vec k * Cinv k i * (C i k' * u k' j) := by
                  calc ∑ k : Fin m, ∑ k' : Fin m, ∑ i : Fin m, q_vec k * Cinv k i * (C i k' * u k' j)
                      = ∑ k : Fin m, ∑ i : Fin m, ∑ k' : Fin m, q_vec k * Cinv k i * (C i k' * u k' j) :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ i : Fin m, ∑ k : Fin m, ∑ k' : Fin m, q_vec k * Cinv k i * (C i k' * u k' j) :=
                        Finset.sum_comm
              _ = ∑ i : Fin m, (∑ k : Fin m, q_vec k * Cinv k i) * u_new i j := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  dsimp only [u_new]
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.mul_sum]
          exact h2 (fun k => q k.succ)
        refine ⟨y, ?_, ?_⟩
        · -- Bound |y i| <= M i via hermite_cramer_bound
          have hproj_eq : orthProj a_tilde (T_int c) = ∑ i : Fin m, (y i : ℝ) • g_vec i := by
            have hT_eq : T_int c = (q 0 : ℝ) • a_tilde +
                ∑ i : Fin m, (y i : ℝ) • (∑ k : Fin m, (C i k : ℝ) • T_int (u k)) := by
              funext x
              dsimp only [T_int, T, a_tilde]
              rw [hc_decomp x]
              simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Int.cast_add,
                Int.cast_mul, Int.cast_sum, u_new, add_div, Finset.sum_div]
              congr 1
              · ring
              · refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
            rw [hT_eq, orthProj_add, orthProj_smul, orthProj_self ha_tilde_ne, smul_zero, zero_add,
              orthProj_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [orthProj_smul, orthProj_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ => by rw [orthProj_smul]
          have hnorm_Tc : vecNorm (orthProj a_tilde (T_int c)) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := by
            refine le_trans (orthProj_norm_le ha_tilde_ne _) ?_
            have hsq : vecNormSq (T_int c) ≤ ((m + 1 : ℕ) : ℝ) := by
              unfold vecNormSq
              calc ∑ j : Fin (m + 1), (T_int c j) ^ 2
                  ≤ ∑ _j : Fin (m + 1), (1 : ℝ) := by
                    refine Finset.sum_le_sum fun j _ => ?_
                    have habs : |T_int c j| ≤ 1 := by
                      dsimp only [T_int, T]
                      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N j : ℝ) + 1),
                        div_le_one (by positivity)]
                      have h1 : |(c j : ℝ)| ≤ (N j : ℝ) := by exact_mod_cast hc j
                      linarith
                    have h2 : |T_int c j| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
                    rw [sq_abs] at h2; linarith
                _ = ((m + 1 : ℕ) : ℝ) := by simp
            have hle : vecNorm (T_int c) ^ 2 ≤ (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 := by
              rw [vecNorm_sq, Real.sq_sqrt (by positivity)]; exact hsq
            exact le_of_sq_le_sq hle (by positivity)
          intro i
          have hcr := hermite_cramer_bound hg_li hH_prod (fun l => (y l : ℝ)) i
          rw [← hproj_eq] at hcr
          have hle_r : |(y i : ℝ)| ≤ H * Real.sqrt ((m + 1 : ℕ) : ℝ) / vecNorm (g_vec i) :=
            le_trans hcr (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnorm_Tc (by positivity)) (hg_pos i).le)
          have hnat_le : (y i).natAbs ≤ M i := by
            refine Nat.le_floor ?_
            have hcast : (((y i).natAbs : ℕ) : ℝ) = |(y i : ℝ)| := by
              rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
            rw [hcast]
            exact hle_r
          rw [← Int.natCast_natAbs]
          exact_mod_cast hnat_le
        · -- Equality of sums in ZMod p
          calc ∑ j : Fin (m + 1), (c j : ZMod p) * v j
              = ∑ j : Fin (m + 1), ((q 0 : ZMod p) * (a' j : ZMod p) * v j +
                  ∑ i : Fin m, (y i : ZMod p) * ((u_new i j : ZMod p) * v j)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hc_decomp j]
                push_cast
                rw [add_mul, Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = (q 0 : ZMod p) * (∑ j : Fin (m + 1), (a' j : ZMod p) * v j) +
                ∑ i : Fin m, (y i : ZMod p) * w i := by
                rw [Finset.sum_add_distrib]
                congr 1
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
            _ = ∑ i : Fin m, (y i : ZMod p) * w i := by rw [ha'_rel, mul_zero, zero_add]
      -- Box size bound: ∏ (2 * M i + 1) <= propStepFactor m * ∏ (2 * N j + 1)
      have hbox_step : (∏ i : Fin m, (2 * (M i : ℝ) + 1)) ≤
          propStepFactor m * (∏ j : Fin (m + 1), (2 * (N j : ℝ) + 1)) := by
        have hterm : ∀ i : Fin m, (2 * (M i : ℝ) + 1) ≤
            (2 * ((m + 1 : ℕ) : ℝ) * H + (2 : ℝ) ^ m) / vecNorm (g_vec i) := by
          intro i
          have hM_le : (M i : ℝ) ≤ H * Real.sqrt ((m + 1 : ℕ) : ℝ) / vecNorm (g_vec i) :=
            Nat.floor_le (by have := hg_pos i; positivity)
          have hsqrt_le : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
            have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
              rw [Real.sq_sqrt (by positivity)]; nlinarith
            exact le_of_sq_le_sq hsq (by positivity)
          have hg_le : vecNorm (g_vec i) ≤ (2 : ℝ) ^ m := by
            simpa only [mul_one] using hC_norm i
          have h1_le : 1 ≤ (2 : ℝ) ^ m / vecNorm (g_vec i) := by
            rw [le_div_iff₀ (hg_pos i), one_mul]; exact hg_le
          have h2M : 2 * (M i : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) * H / vecNorm (g_vec i) := by
            calc 2 * (M i : ℝ)
                ≤ 2 * (H * Real.sqrt ((m + 1 : ℕ) : ℝ) / vecNorm (g_vec i)) := by linarith
              _ ≤ 2 * (H * ((m + 1 : ℕ) : ℝ) / vecNorm (g_vec i)) := by
                  refine mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) (hg_pos i).le)
                    (by norm_num)
              _ = 2 * ((m + 1 : ℕ) : ℝ) * H / vecNorm (g_vec i) := by ring
          rw [add_div]
          linarith
        have hprod_le : ∏ i : Fin m, (2 * (M i : ℝ) + 1) ≤
            (2 * ((m + 1 : ℕ) : ℝ) * H + (2 : ℝ) ^ m) ^ m / ∏ i : Fin m, vecNorm (g_vec i) := by
          calc ∏ i : Fin m, (2 * (M i : ℝ) + 1)
              ≤ ∏ i : Fin m, ((2 * ((m + 1 : ℕ) : ℝ) * H + (2 : ℝ) ^ m) / vecNorm (g_vec i)) :=
                finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => by positivity) (fun i _ => hterm i)
            _ = (2 * ((m + 1 : ℕ) : ℝ) * H + (2 : ℝ) ^ m) ^ m / ∏ i : Fin m, vecNorm (g_vec i) := by
                rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        -- Hadamard: sqrt(gramDet b) = sqrt(gramDet g_vec) <= ∏ vecNorm(g_vec i)
        have hhad_g : Real.sqrt (gramDet b) ≤ ∏ i : Fin m, vecNorm (g_vec i) := by
          rw [← hg_gd]
          have h1 := hadamard_gramDet g_vec
          have hsq : Real.sqrt (gramDet g_vec) ^ 2 ≤ (∏ i : Fin m, vecNorm (g_vec i)) ^ 2 := by
            rw [Real.sq_sqrt (gramDet_nonneg _), ← Finset.prod_pow]
            have heq : ∏ i : Fin m, vecNorm (g_vec i) ^ 2 = ∏ i : Fin m, vecNormSq (g_vec i) :=
              Finset.prod_congr rfl fun i _ => vecNorm_sq (g_vec i)
            rw [heq]; exact h1
          exact le_of_sq_le_sq hsq (Finset.prod_nonneg fun _ _ => vecNorm_nonneg _)
        have hinv_gd : 1 / Real.sqrt (gramDet b) ≤
            4 * ((m + 1 : ℕ) : ℝ) * ∏ j : Fin (m + 1), (2 * (N j : ℝ) + 1) := by
          rw [hb_gd, Real.sqrt_div (by norm_num), Real.sqrt_one,
            Real.sqrt_mul (vecNormSq_nonneg _), Real.sqrt_sq (Finset.prod_nonneg fun _ _ => by positivity)]
          have h1 : 1 / (1 / (vecNorm a_tilde * ∏ j : Fin (m + 1), ((N j : ℝ) + 1))) =
              vecNorm a_tilde * ∏ j : Fin (m + 1), ((N j : ℝ) + 1) := by
            rw [one_div_one_div]
          change 1 / (1 / (vecNorm a_tilde * ∏ j : Fin (m + 1), ((N j : ℝ) + 1))) ≤ _
          rw [h1]
          have hsqrt_le : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
            have h1' : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
              rw [Real.sq_sqrt (by positivity)]; nlinarith
            exact le_of_sq_le_sq hsq (by positivity)
          have ha_le' : vecNorm a_tilde ≤ 4 * ((m + 1 : ℕ) : ℝ) :=
            le_trans ha_tilde_norm (by linarith)
          have hprod_N : ∏ j : Fin (m + 1), ((N j : ℝ) + 1) ≤ ∏ j : Fin (m + 1), (2 * (N j : ℝ) + 1) :=
            finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => by positivity)
              (fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) (N j)])
          exact mul_le_mul ha_le' hprod_N (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
        have hsqrt_pos : 0 < Real.sqrt (gramDet b) := Real.sqrt_pos.mpr hb_gd_pos
        calc ∏ i : Fin m, (2 * (M i : ℝ) + 1)
            ≤ (2 * ((m + 1 : ℕ) : ℝ) * H + (2 : ℝ) ^ m) ^ m / ∏ i : Fin m, vecNorm (g_vec i) := hprod_le
          _ ≤ (2 * ((m + 1 : ℕ) : ℝ) * H + (2 : ℝ) ^ m) ^ m / Real.sqrt (gramDet b) :=
              div_le_div_of_nonneg_left (by positivity) hsqrt_pos hhad_g
          _ = (2 * ((m + 1 : ℕ) : ℝ) * H + (2 : ℝ) ^ m) ^ m * (1 / Real.sqrt (gramDet b)) := by ring
          _ ≤ (2 * ((m + 1 : ℕ) : ℝ) * H + (2 : ℝ) ^ m) ^ m *
                (4 * ((m + 1 : ℕ) : ℝ) * ∏ j : Fin (m + 1), (2 * (N j : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hinv_gd (by positivity)
          _ = propStepFactor m * ∏ j : Fin (m + 1), (2 * (N j : ℝ) + 1) := by
              dsimp only [propStepFactor, H]; ring
      -- Recursive call on rank m
      have hp_rec : 4 * properFactor m * (∏ i : Fin m, (2 * (M i : ℝ) + 1)) < (p : ℝ) := by
        have hpf_nn : 0 ≤ properFactor m := le_trans (by norm_num) (one_le_properFactor m)
        have h1 : 4 * properFactor m * (∏ i : Fin m, (2 * (M i : ℝ) + 1)) ≤
            4 * properFactor (m + 1) * (∏ j : Fin (m + 1), (2 * (N j : ℝ) + 1)) := by
          calc 4 * properFactor m * (∏ i : Fin m, (2 * (M i : ℝ) + 1))
              ≤ 4 * properFactor m * (propStepFactor m * (∏ j : Fin (m + 1), (2 * (N j : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left hbox_step (by positivity)
            _ = 4 * (propStepFactor m * properFactor m) * (∏ j : Fin (m + 1), (2 * (N j : ℝ) + 1)) := by ring
            _ = 4 * properFactor (m + 1) * (∏ j : Fin (m + 1), (2 * (N j : ℝ) + 1)) := rfl
        exact lt_of_le_of_lt h1 hp_big
      obtain ⟨r, M', w', hr_le, hrec_cont, hrec_prop, hrec_box⟩ := properize_gap m M w hp_rec
      refine ⟨r, M', w', le_trans hr_le (Nat.le_succ m), ?_, hrec_prop, ?_⟩
      · intro c hc
        obtain ⟨y, hy, hcy⟩ := hcontain c hc
        obtain ⟨y', hy', hyy'⟩ := hrec_cont y hy
        exact ⟨y', hy', hcy.trans hyy'⟩
      · calc ∏ i : Fin r, (2 * (M' i : ℝ) + 1)
            ≤ properFactor m * ∏ i : Fin m, (2 * (M i : ℝ) + 1) := hrec_box
          _ ≤ properFactor m * (propStepFactor m * ∏ j : Fin (m + 1), (2 * (N j : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hbox_step (le_trans (by norm_num) (one_le_properFactor m))
          _ = properFactor (m + 1) * ∏ j : Fin (m + 1), (2 * (N j : ℝ) + 1) := by
              rw [show properFactor (m + 1) = propStepFactor m * properFactor m from rfl]; ring

lemma properFactor_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : properFactor d₁ ≤ properFactor d₂ := by
  induction h with
  | refl => exact le_refl _
  | @step k _ ih =>
    change properFactor d₁ ≤ propStepFactor k * properFactor k
    have h1 := one_le_propStepFactor k
    have h2 : 0 ≤ properFactor k := le_trans (by norm_num) (one_le_properFactor k)
    nlinarith

open scoped Pointwise in
lemma freiman_two_proper {K : ℝ} (hK1 : 1 ≤ K) :
    ∃ (d_max : ℕ) (C_F : ℝ), 1 ≤ C_F ∧
      ∀ {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)},
        A.Nonempty → ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →
        100 * K ^ 16 * (A.card : ℝ) + 100 < (p : ℝ) →
        4 * C_F * (A.card : ℝ) < (p : ℝ) →
        ∃ (r : ℕ) (M : Fin r → ℕ) (w : Fin r → ZMod p),
          r ≤ d_max ∧
          (∀ a ∈ A, ∃ y : Fin r → ℤ, (∀ i, |y i| ≤ (M i : ℤ)) ∧
            a = ∑ i, (y i : ZMod p) * w i) ∧
          (∀ y₁ y₂ : Fin r → ℤ, (∀ i, |y₁ i| ≤ 2 * (M i : ℤ)) → (∀ i, |y₂ i| ≤ 2 * (M i : ℤ)) →
            ∑ i, (y₁ i : ZMod p) * w i = ∑ i, (y₂ i : ZMod p) * w i → y₁ = y₂) ∧
          (∏ i : Fin r, (2 * (M i : ℝ) + 1)) ≤ C_F * (A.card : ℝ) := by
  let D0 : ℕ := Nat.ceil (2 * (128 * K ^ 16 + 256) ^ 2) + 1
  let X0 : ℕ := Nat.ceil (K ^ 5 * (8 * (D0 : ℝ)) ^ D0 * (2 : ℝ) ^ (D0 ^ 2))
  let d_max : ℕ := D0 + X0
  let C_np : ℝ := (3 : ℝ) ^ X0 * (2 : ℝ) ^ D0 * K ^ 4
  let C_F : ℝ := properFactor d_max * C_np
  have hC_np_ge1 : 1 ≤ C_np := by
    dsimp only [C_np]
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ X0 := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ D0 := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ K ^ 4 := one_le_pow₀ hK1
    have h12 : (1 : ℝ) ≤ (3 : ℝ) ^ X0 * (2 : ℝ) ^ D0 := by nlinarith
    nlinarith
  have hC_F_ge1 : 1 ≤ C_F := by
    dsimp only [C_F]
    have h1 := one_le_properFactor d_max
    nlinarith
  refine ⟨d_max, C_F, hC_F_ge1, ?_⟩
  intro p _ A hA hK hp1 hp2
  obtain ⟨d, N, v, hd_le, hA_cov, hbox_np⟩ := freiman_nonproper_gap hA hK1 hK hp1
  have hp_prop : 4 * properFactor d * (∏ j : Fin d, (2 * (N j : ℝ) + 1)) < (p : ℝ) := by
    have hpf_le : properFactor d ≤ properFactor d_max := properFactor_mono hd_le
    have h1 : 4 * properFactor d * (∏ j : Fin d, (2 * (N j : ℝ) + 1)) ≤ 4 * C_F * (A.card : ℝ) := by
      have hpf_nn : 0 ≤ properFactor d := le_trans (by norm_num) (one_le_properFactor d)
      calc 4 * properFactor d * (∏ j : Fin d, (2 * (N j : ℝ) + 1))
          ≤ 4 * properFactor d * (C_np * (A.card : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            dsimp only [C_np, D0, X0]
            linarith [hbox_np]
        _ ≤ 4 * properFactor d_max * (C_np * (A.card : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 4 * C_F * (A.card : ℝ) := by dsimp only [C_F]; ring
    exact lt_of_le_of_lt h1 hp2
  obtain ⟨r, M, w, hr_le, hcont, hprop, hbox_p⟩ := properize_gap d N v hp_prop
  refine ⟨r, M, w, le_trans hr_le hd_le, ?_, hprop, ?_⟩
  · intro a ha
    obtain ⟨c, hc, ha_eq⟩ := hA_cov a ha
    obtain ⟨y, hy, hcy⟩ := hcont c hc
    exact ⟨y, hy, ha_eq.trans hcy⟩
  · have hpf_le : properFactor d ≤ properFactor d_max := properFactor_mono hd_le
    calc ∏ i : Fin r, (2 * (M i : ℝ) + 1)
        ≤ properFactor d * (∏ j : Fin d, (2 * (N j : ℝ) + 1)) := hbox_p
      _ ≤ properFactor d_max * (C_np * (A.card : ℝ)) := by
          refine mul_le_mul hpf_le ?_ (Finset.prod_nonneg fun _ _ => by positivity)
            (le_trans (by norm_num) (one_le_properFactor d_max))
          dsimp only [C_np, D0, X0]
          linarith [hbox_np]
      _ = C_F * (A.card : ℝ) := by dsimp only [C_F]; ring


/- ============================================================
   Part 5: Counting Exceptional Hyperplanes (Regime 3b)
   ============================================================ -/

lemma distInt_nonneg' (x : ℝ) : 0 ≤ Audit.A2790.distInt x := abs_nonneg _

lemma distInt_le_half' (x : ℝ) : Audit.A2790.distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_neg' (x : ℝ) : Audit.A2790.distInt (-x) = Audit.A2790.distInt x := by
  apply le_antisymm
  · have h := distInt_le_abs_sub_int (-x) (-round x)
    push_cast at h
    have heq : -x - -((round x : ℝ)) = -(x - (round x : ℝ)) := by ring
    rw [heq, abs_neg] at h
    exact h
  · have h := distInt_le_abs_sub_int x (-round (-x))
    push_cast at h
    have heq : x - -((round (-x) : ℝ)) = -((-x) - (round (-x) : ℝ)) := by ring
    rw [heq, abs_neg] at h
    exact h

lemma distInt_add_le' (x y : ℝ) :
    Audit.A2790.distInt (x + y) ≤ Audit.A2790.distInt x + Audit.A2790.distInt y := by
  have h := distInt_le_abs_sub_int (x + y) (round x + round y)
  push_cast at h
  have hsplit : x + y - ((round x : ℝ) + (round y : ℝ)) =
      (x - (round x : ℝ)) + (y - (round y : ℝ)) := by ring
  rw [hsplit] at h
  exact h.trans (abs_add_le _ _)

lemma distInt_zmod_add_le' {p : ℕ} [Fact p.Prime] (u v : ZMod p) :
    Audit.A2790.distInt (((u + v).val : ℝ) / (p : ℝ)) ≤
      Audit.A2790.distInt ((u.val : ℝ) / (p : ℝ)) +
      Audit.A2790.distInt ((v.val : ℝ) / (p : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hdvd : (p : ℤ) ∣ (((u + v).val : ℤ) - ((u.val : ℤ) + (v.val : ℤ))) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; simp
  rcases hdvd with ⟨q, hq⟩
  have heq : ((u + v).val : ℝ) / (p : ℝ) =
      ((u.val : ℝ) / (p : ℝ) + (v.val : ℝ) / (p : ℝ)) + (q : ℝ) := by
    have hqr : ((u + v).val : ℝ) - ((u.val : ℝ) + (v.val : ℝ)) = (p : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    field_simp; linarith
  rw [heq, distInt_add_int]
  exact distInt_add_le' _ _

lemma distInt_zmod_neg' {p : ℕ} [Fact p.Prime] (u : ZMod p) :
    Audit.A2790.distInt (((-u).val : ℝ) / (p : ℝ)) =
      Audit.A2790.distInt ((u.val : ℝ) / (p : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hdvd : (p : ℤ) ∣ (((-u).val : ℤ) + (u.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; simp
  rcases hdvd with ⟨q, hq⟩
  have heq : ((-u).val : ℝ) / (p : ℝ) = -((u.val : ℝ) / (p : ℝ)) + (q : ℝ) := by
    have hqr : ((-u).val : ℝ) + (u.val : ℝ) = (p : ℝ) * (q : ℝ) := by exact_mod_cast hq
    field_simp; linarith
  rw [heq, distInt_add_int, distInt_neg']

lemma distInt_zmod_sub_le' {p : ℕ} [Fact p.Prime] (u v : ZMod p) :
    Audit.A2790.distInt (((u - v).val : ℝ) / (p : ℝ)) ≤
      Audit.A2790.distInt ((u.val : ℝ) / (p : ℝ)) +
      Audit.A2790.distInt ((v.val : ℝ) / (p : ℝ)) := by
  rw [sub_eq_add_neg]
  exact (distInt_zmod_add_le' u (-v)).trans_eq (by rw [distInt_zmod_neg'])

lemma cos_two_pi_eq_sub_two_sin_sq' (x : ℝ) :
    Real.cos (2 * Real.pi * x) = 1 - 2 * (Real.sin (Real.pi * Audit.A2790.distInt x)) ^ 2 := by
  have hshift : 2 * Real.pi * x =
      2 * Real.pi * (x - (round x : ℝ)) + (round x : ℝ) * (2 * Real.pi) := by ring
  rw [hshift, Real.cos_add_int_mul_two_pi]
  have h1 : 2 * Real.pi * (x - (round x : ℝ)) = 2 * (Real.pi * (x - (round x : ℝ))) := by ring
  rw [h1, Real.cos_two_mul']
  have hsq : (Real.sin (Real.pi * (x - (round x : ℝ)))) ^ 2 =
      (Real.sin (Real.pi * Audit.A2790.distInt x)) ^ 2 := by
    unfold Audit.A2790.distInt
    rcases le_or_gt 0 (x - (round x : ℝ)) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, Real.sin_neg, neg_sq]
  rw [hsq]
  have hcs := Real.sin_sq_add_cos_sq (Real.pi * (x - (round x : ℝ)))
  rw [hsq] at hcs
  linarith

lemma cos_le_one_sub_eight_sq' (x : ℝ) :
    Real.cos (2 * Real.pi * x) ≤ 1 - 8 * (Audit.A2790.distInt x) ^ 2 := by
  rw [cos_two_pi_eq_sub_two_sin_sq']
  have ht0 : 0 ≤ Audit.A2790.distInt x := distInt_nonneg' x
  have ht1 : Audit.A2790.distInt x ≤ 1 / 2 := distInt_le_half' x
  have hsin : 2 * Audit.A2790.distInt x ≤ Real.sin (Real.pi * Audit.A2790.distInt x) := by
    have h := Real.mul_le_sin (show 0 ≤ Real.pi * Audit.A2790.distInt x by positivity)
      (show Real.pi * Audit.A2790.distInt x ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    have hmul : (2 / Real.pi) * (Real.pi * Audit.A2790.distInt x) = 2 * Audit.A2790.distInt x := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    linarith
  have hsq : (2 * Audit.A2790.distInt x) ^ 2 ≤ (Real.sin (Real.pi * Audit.A2790.distInt x)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hsin 2
  nlinarith

lemma specF_le_exp_neg_two_sum' {n p : ℕ} (a : Fin n → ZMod p) (ξ : ZMod p) :
    Audit.A2790.specF a ξ ≤
      Real.exp (-2 * ∑ j : Fin n, (Audit.A2790.distInt (((a j * ξ).val : ℝ) / (p : ℝ))) ^ 2) := by
  unfold Audit.A2790.specF
  rw [Finset.mul_sum, Real.exp_sum]
  refine finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => Real.sqrt_nonneg _) fun j _ => ?_
  set t : ℝ := Audit.A2790.distInt (((a j * ξ).val : ℝ) / (p : ℝ))
  have hcos : Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) ≤ 1 - 8 * t ^ 2 := by
    have harg : 2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ) =
        2 * Real.pi * (((a j * ξ).val : ℝ) / (p : ℝ)) := by ring
    rw [harg]
    exact cos_le_one_sub_eight_sq' _
  have h1 : 1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) ≤
      Real.exp (-4 * t ^ 2) := by
    have hlin : 1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) ≤
        1 - 4 * t ^ 2 := by linarith
    exact hlin.trans (by linarith [Real.add_one_le_exp (-4 * t ^ 2)])
  calc Real.sqrt (1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)))
      ≤ Real.sqrt (Real.exp (-4 * t ^ 2)) := Real.sqrt_le_sqrt h1
    _ = Real.exp (-2 * t ^ 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
        congr 1; ring

lemma bohrNorm_sum_sq_le {n p : ℕ} [Fact p.Prime] (a : Fin n → ZMod p) {ε₂ : ℝ}
    (hε₂_pos : 0 < ε₂) (hε₂_le : ε₂ ≤ 1) :
    ∑ j : Fin n, (Audit.A2790.bohrNorm (Audit.A2790.spectrum a ε₂) (a j)) ^ 2 ≤
      2 * Real.log (1 / ε₂) := by
  classical
  set Λ := Audit.A2790.spectrum a ε₂
  have h0_mem : (0 : ZMod p) ∈ Λ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hspec0 : Audit.A2790.specF a 0 = 1 := by
      unfold Audit.A2790.specF
      refine Finset.prod_eq_one fun j _ => ?_
      simp [Real.cos_zero]; norm_num
    rw [hspec0]; exact hε₂_le
  have hΛ_pos : (0 : ℝ) < (Λ.card : ℝ) := by
    exact_mod_cast (Finset.nonempty_of_ne_empty (Finset.ne_empty_of_mem h0_mem)).card_pos
  have hsingle : ∀ ξ ∈ Λ,
      ∑ j : Fin n, (Audit.A2790.distInt (((a j * ξ).val : ℝ) / (p : ℝ))) ^ 2 ≤
        (1 / 2) * Real.log (1 / ε₂) := by
    intro ξ hξ
    have hge : ε₂ ≤ Audit.A2790.specF a ξ := (Finset.mem_filter.mp hξ).2
    have hle := le_trans hge (specF_le_exp_neg_two_sum' a ξ)
    have hlog := Real.log_le_log hε₂_pos hle
    rw [Real.log_exp] at hlog
    have hlog_inv : Real.log (1 / ε₂) = -Real.log ε₂ := by
      rw [Real.log_div one_ne_zero hε₂_pos.ne', Real.log_one, zero_sub]
    linarith
  have hpair : ∀ ξ ∈ Λ, ∀ ξ' ∈ Λ,
      ∑ j : Fin n, (Audit.A2790.distInt (((a j * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2 ≤
        2 * Real.log (1 / ε₂) := by
    intro ξ hξ ξ' hξ'
    have hterm : ∀ j : Fin n,
        (Audit.A2790.distInt (((a j * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2 ≤
          2 * (Audit.A2790.distInt (((a j * ξ).val : ℝ) / (p : ℝ))) ^ 2 +
          2 * (Audit.A2790.distInt (((a j * ξ').val : ℝ) / (p : ℝ))) ^ 2 := by
      intro j
      have htri : Audit.A2790.distInt (((a j * (ξ - ξ')).val : ℝ) / (p : ℝ)) ≤
          Audit.A2790.distInt (((a j * ξ).val : ℝ) / (p : ℝ)) +
          Audit.A2790.distInt (((a j * ξ').val : ℝ) / (p : ℝ)) := by
        rw [mul_sub]; exact distInt_zmod_sub_le' (a j * ξ) (a j * ξ')
      have hsq : (Audit.A2790.distInt (((a j * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2 ≤
          (Audit.A2790.distInt (((a j * ξ).val : ℝ) / (p : ℝ)) +
           Audit.A2790.distInt (((a j * ξ').val : ℝ) / (p : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (distInt_nonneg' _) htri 2
      nlinarith [sq_nonneg (Audit.A2790.distInt (((a j * ξ).val : ℝ) / (p : ℝ)) -
        Audit.A2790.distInt (((a j * ξ').val : ℝ) / (p : ℝ)))]
    calc ∑ j : Fin n, (Audit.A2790.distInt (((a j * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2
        ≤ ∑ j : Fin n, (2 * (Audit.A2790.distInt (((a j * ξ).val : ℝ) / (p : ℝ))) ^ 2 +
            2 * (Audit.A2790.distInt (((a j * ξ').val : ℝ) / (p : ℝ))) ^ 2) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = 2 * (∑ j : Fin n, (Audit.A2790.distInt (((a j * ξ).val : ℝ) / (p : ℝ))) ^ 2) +
          2 * (∑ j : Fin n, (Audit.A2790.distInt (((a j * ξ').val : ℝ) / (p : ℝ))) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * ((1 / 2) * Real.log (1 / ε₂)) + 2 * ((1 / 2) * Real.log (1 / ε₂)) := by
          linarith [hsingle ξ hξ, hsingle ξ' hξ']
      _ = 2 * Real.log (1 / ε₂) := by ring
  have hsq_eq : ∀ j : Fin n, (Audit.A2790.bohrNorm Λ (a j)) ^ 2 =
      (1 / ((Λ.card : ℝ) ^ 2)) *
        ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (Audit.A2790.distInt (((a j * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2 := by
    intro j
    unfold Audit.A2790.bohrNorm
    exact Real.sq_sqrt (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  simp_rw [hsq_eq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hswap : ∑ ξ ∈ Λ, ∑ j : Fin n, ∑ ξ' ∈ Λ,
        (Audit.A2790.distInt (((a j * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2 =
      ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, ∑ j : Fin n,
        (Audit.A2790.distInt (((a j * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  have hsum_le : ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, ∑ j : Fin n,
        (Audit.A2790.distInt (((a j * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2 ≤
      (Λ.card : ℝ) ^ 2 * (2 * Real.log (1 / ε₂)) := by
    calc ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, ∑ j : Fin n,
          (Audit.A2790.distInt (((a j * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2
        ≤ ∑ _ξ ∈ Λ, ∑ _ξ' ∈ Λ, (2 * Real.log (1 / ε₂)) :=
          Finset.sum_le_sum fun ξ hξ => Finset.sum_le_sum fun ξ' hξ' => hpair ξ hξ ξ' hξ'
      _ = (Λ.card : ℝ) ^ 2 * (2 * Real.log (1 / ε₂)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
  calc (1 / ((Λ.card : ℝ) ^ 2)) * _
      ≤ (1 / ((Λ.card : ℝ) ^ 2)) * ((Λ.card : ℝ) ^ 2 * (2 * Real.log (1 / ε₂))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * Real.log (1 / ε₂) := by field_simp [hΛ_pos.ne']

lemma bohrNorm_zero' {p : ℕ} (Λ : Finset (ZMod p)) : Audit.A2790.bohrNorm Λ 0 = 0 := by
  unfold Audit.A2790.bohrNorm
  have h0 : Audit.A2790.distInt (0 : ℝ) = 0 := by
    unfold Audit.A2790.distInt; simp
  simp [h0]

lemma bohrNorm_add_le' {p : ℕ} [Fact p.Prime] (Λ : Finset (ZMod p)) (x y : ZMod p) :
    Audit.A2790.bohrNorm Λ (x + y) ≤ Audit.A2790.bohrNorm Λ x + Audit.A2790.bohrNorm Λ y := by
  unfold Audit.A2790.bohrNorm
  by_cases hΛ : Λ = ∅
  · subst hΛ; simp
  · let u : ZMod p × ZMod p → ℝ := fun q => Audit.A2790.distInt (((x * (q.1 - q.2)).val : ℝ) / (p : ℝ))
    let v : ZMod p × ZMod p → ℝ := fun q => Audit.A2790.distInt (((y * (q.1 - q.2)).val : ℝ) / (p : ℝ))
    let w : ZMod p × ZMod p → ℝ := fun q => Audit.A2790.distInt ((((x + y) * (q.1 - q.2)).val : ℝ) / (p : ℝ))
    have hprod_sum : ∀ f : ZMod p × ZMod p → ℝ,
        ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, f (ξ, ξ') = ∑ q ∈ Λ ×ˢ Λ, f q := fun f =>
      (Finset.sum_product Λ Λ f).symm
    change Real.sqrt ((1 / ((Λ.card : ℝ) ^ 2)) * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (w (ξ, ξ')) ^ 2) ≤
      Real.sqrt ((1 / ((Λ.card : ℝ) ^ 2)) * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (u (ξ, ξ')) ^ 2) +
      Real.sqrt ((1 / ((Λ.card : ℝ) ^ 2)) * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (v (ξ, ξ')) ^ 2)
    rw [hprod_sum (fun q => (w q) ^ 2), hprod_sum (fun q => (u q) ^ 2),
      hprod_sum (fun q => (v q) ^ 2)]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hw_le : ∀ q ∈ Λ ×ˢ Λ, w q ≤ u q + v q := fun q _ => by
      have : (x + y) * (q.1 - q.2) = x * (q.1 - q.2) + y * (q.1 - q.2) := by ring
      simpa only [w, u, v, this] using distInt_zmod_add_le' (x * (q.1 - q.2)) (y * (q.1 - q.2))
    have hsum_w : ∑ q ∈ Λ ×ˢ Λ, (w q) ^ 2 ≤ ∑ q ∈ Λ ×ˢ Λ, (u q + v q) ^ 2 :=
      Finset.sum_le_sum fun q hq => pow_le_pow_left₀ (distInt_nonneg' _) (hw_le q hq) 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Λ ×ˢ Λ) u v
    have hcs_sqrt : ∑ q ∈ Λ ×ˢ Λ, u q * v q ≤
        Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (u q) ^ 2) * Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (v q) ^ 2) := by
      have h1 : (∑ q ∈ Λ ×ˢ Λ, u q * v q) ≤ |∑ q ∈ Λ ×ˢ Λ, u q * v q| := le_abs_self _
      rw [← Real.sqrt_sq_eq_abs] at h1
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact h1.trans (Real.sqrt_le_sqrt hcs)
    have hsq : ∑ q ∈ Λ ×ˢ Λ, (u q + v q) ^ 2 ≤
        (Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (u q) ^ 2) + Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (v q) ^ 2)) ^ 2 := by
      have hexp : ∑ q ∈ Λ ×ˢ Λ, (u q + v q) ^ 2 =
          (∑ q ∈ Λ ×ˢ Λ, (u q) ^ 2) + 2 * (∑ q ∈ Λ ×ˢ Λ, u q * v q) + (∑ q ∈ Λ ×ˢ Λ, (v q) ^ 2) := by
        simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      linarith
    calc Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (w q) ^ 2)
        ≤ Real.sqrt ((Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (u q) ^ 2) +
            Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (v q) ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt (hsum_w.trans hsq)
      _ = Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (u q) ^ 2) + Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (v q) ^ 2) :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma bohrNorm_natMul_le {p : ℕ} [Fact p.Prime] (Λ : Finset (ZMod p)) (x : ZMod p) :
    ∀ m : ℕ, Audit.A2790.bohrNorm Λ ((m : ZMod p) * x) ≤ (m : ℝ) * Audit.A2790.bohrNorm Λ x
  | 0 => by simp [bohrNorm_zero']
  | m + 1 => by
    have h1 : (((m + 1 : ℕ) : ZMod p) * x) = (m : ZMod p) * x + x := by push_cast; ring
    rw [h1]
    have htri := bohrNorm_add_le' Λ ((m : ZMod p) * x) x
    have hih := bohrNorm_natMul_le Λ x m
    push_cast
    linarith

lemma small_bohr_shrunk_box {p r : ℕ} {M : Fin r → ℕ} {w : Fin r → ZMod p}
    (hprop : ∀ y₁ y₂ : Fin r → ℤ, (∀ i, |y₁ i| ≤ 2 * (M i : ℤ)) → (∀ i, |y₂ i| ≤ 2 * (M i : ℤ)) →
      ∑ i, (y₁ i : ZMod p) * w i = ∑ i, (y₂ i : ZMod p) * w i → y₁ = y₂)
    {x : ZMod p} {t : ℕ} (ht : 1 ≤ t)
    (hmul : ∀ m : ℕ, m ≤ t → ∃ y : Fin r → ℤ, (∀ i, |y i| ≤ (M i : ℤ)) ∧
      (m : ZMod p) * x = ∑ i, (y i : ZMod p) * w i) :
    ∃ y : Fin r → ℤ, (∀ i, |y i| ≤ ((M i / t : ℕ) : ℤ)) ∧ x = ∑ i, (y i : ZMod p) * w i := by
  obtain ⟨y₁, hy₁_le, hy₁_eq⟩ := hmul 1 ht
  simp only [Nat.cast_one, one_mul] at hy₁_eq
  have hstep : ∀ m : ℕ, m ≤ t → ∀ i : Fin r, |(m : ℤ) * y₁ i| ≤ (M i : ℤ) := by
    intro m
    induction m with
    | zero => intro _ i; simp
    | succ m ih =>
      intro hm_le
      have hprev := ih (Nat.le_of_succ_le hm_le)
      obtain ⟨y', hy'_le, hy'_eq⟩ := hmul (m + 1) hm_le
      have h2le : ∀ i : Fin r, |((m + 1 : ℕ) : ℤ) * y₁ i| ≤ 2 * (M i : ℤ) := by
        intro i
        have heq : ((m + 1 : ℕ) : ℤ) * y₁ i = (m : ℤ) * y₁ i + y₁ i := by push_cast; ring
        rw [heq]
        have htri := abs_add_le ((m : ℤ) * y₁ i) (y₁ i)
        linarith [hprev i, hy₁_le i]
      have hy'_2le : ∀ i : Fin r, |y' i| ≤ 2 * (M i : ℤ) := fun i => by
        have := hy'_le i; linarith [Nat.cast_nonneg (α := ℤ) (M i)]
      have hsum_eq : ∑ i : Fin r, ((((m + 1 : ℕ) : ℤ) * y₁ i : ℤ) : ZMod p) * w i =
          ∑ i : Fin r, (y' i : ZMod p) * w i := by
        rw [← hy'_eq, hy₁_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      have heq_y : (fun i => ((m + 1 : ℕ) : ℤ) * y₁ i) = y' := hprop _ y' h2le hy'_2le hsum_eq
      intro i
      have hi := congrFun heq_y i
      rw [hi]; exact hy'_le i
  refine ⟨y₁, fun i => ?_, hy₁_eq⟩
  have hti := hstep t (le_refl t) i
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg t)] at hti
  have hnat : t * (y₁ i).natAbs ≤ M i := by
    have : (t : ℤ) * ((y₁ i).natAbs : ℤ) ≤ (M i : ℤ) := by
      rwa [Int.natCast_natAbs]
    exact_mod_cast this
  have hdiv : (y₁ i).natAbs ≤ M i / t := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  rw [← Int.natCast_natAbs]
  exact_mod_cast hdiv

lemma shrunk_box_card_le {r : ℕ} (B : Fin r → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hex : ∃ i₀ : Fin r, t ≤ B i₀) :
    ((Fintype.piFinset fun i : Fin r =>
      Finset.Icc (-((B i / t : ℕ) : ℤ)) ((B i / t : ℕ) : ℤ)).card : ℝ) ≤
      (2 / (t : ℝ)) * ∏ i : Fin r, (2 * (B i : ℝ) + 1) := by
  obtain ⟨i₀, hi₀⟩ := hex
  rw [Fintype.card_piFinset, Nat.cast_prod]
  have hcard_i : ∀ i : Fin r, ((Finset.Icc (-((B i / t : ℕ) : ℤ)) ((B i / t : ℕ) : ℤ)).card : ℝ) =
      2 * ((B i / t : ℕ) : ℝ) + 1 := by
    intro i
    rw [Int.card_Icc]
    have h1 : ((B i / t : ℕ) : ℤ) + 1 - -((B i / t : ℕ) : ℤ) = (2 * (B i / t) + 1 : ℕ) := by
      push_cast; ring
    rw [h1, Int.toNat_natCast]; push_cast; ring
  simp_rw [hcard_i]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => 2 * ((B i / t : ℕ) : ℝ) + 1) (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ (fun i => 2 * (B i : ℝ) + 1) (Finset.mem_univ i₀)]
  have hi₀_le : 2 * ((B i₀ / t : ℕ) : ℝ) + 1 ≤ (2 / (t : ℝ)) * (2 * (B i₀ : ℝ) + 1) := by
    have hge1 : 1 ≤ B i₀ / t := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have hge1_r : (1 : ℝ) ≤ ((B i₀ / t : ℕ) : ℝ) := by exact_mod_cast hge1
    have hdiv_le : ((B i₀ / t : ℕ) : ℝ) ≤ (B i₀ : ℝ) / (t : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < t))]
      exact_mod_cast Nat.div_mul_le_self (B i₀) t
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have h3 : 2 * ((B i₀ / t : ℕ) : ℝ) + 1 ≤ 3 * ((B i₀ : ℝ) / (t : ℝ)) := by linarith
    have h4 : 3 * ((B i₀ : ℝ) / (t : ℝ)) ≤ (2 / (t : ℝ)) * (2 * (B i₀ : ℝ) + 1) := by
      rw [show (2 / (t : ℝ)) * (2 * (B i₀ : ℝ) + 1) = (4 * (B i₀ : ℝ) + 2) / (t : ℝ) by ring,
        show 3 * ((B i₀ : ℝ) / (t : ℝ)) = (3 * (B i₀ : ℝ)) / (t : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (B i₀)]) ht_pos.le
    exact le_trans h3 h4
  have hrest_le : ∏ i ∈ Finset.univ.erase i₀, (2 * ((B i / t : ℕ) : ℝ) + 1) ≤
      ∏ i ∈ Finset.univ.erase i₀, (2 * (B i : ℝ) + 1) := by
    refine finset_prod_le_prod_real _ _ _ (fun _ _ => by positivity) fun i _ => ?_
    have : (B i / t : ℕ) ≤ B i := Nat.div_le_self _ _
    have : ((B i / t : ℕ) : ℝ) ≤ (B i : ℝ) := by exact_mod_cast this
    linarith
  calc (2 * ((B i₀ / t : ℕ) : ℝ) + 1) * ∏ i ∈ Finset.univ.erase i₀, (2 * ((B i / t : ℕ) : ℝ) + 1)
      ≤ ((2 / (t : ℝ)) * (2 * (B i₀ : ℝ) + 1)) * ∏ i ∈ Finset.univ.erase i₀, (2 * (B i : ℝ) + 1) :=
        mul_le_mul hi₀_le hrest_le (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    _ = (2 / (t : ℝ)) * ((2 * (B i₀ : ℝ) + 1) * ∏ i ∈ Finset.univ.erase i₀, (2 * (B i : ℝ) + 1)) := by ring

lemma card_finset_card_le {n D : ℕ} :
    (((Finset.univ : Finset (Finset (Fin n))).filter (fun I => I.card ≤ D)).card : ℝ) ≤
      ((n : ℝ) + 1) ^ D := by
  classical
  let map_fn : (Fin D → Option (Fin n)) → Finset (Fin n) :=
    fun f => Finset.univ.biUnion fun i : Fin D => match f i with | none => ∅ | some x => {x}
  have hsurj : Set.SurjOn map_fn (Finset.univ : Finset (Fin D → Option (Fin n)))
      (((Finset.univ : Finset (Finset (Fin n))).filter (fun I => I.card ≤ D)) : Set (Finset (Fin n))) := by
    intro I hI
    have hcard : I.card ≤ D := (Finset.mem_filter.mp hI).2
    let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (by simp)).symm
    let f : Fin D → Option (Fin n) := fun i =>
      if h : i.val < I.card then some (eI ⟨i.val, h⟩).val else none
    refine ⟨f, Finset.mem_univ f, ?_⟩
    ext x
    simp only [map_fn, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [f] at hi
      split_ifs at hi with hlt
      · simp only [Finset.mem_singleton] at hi
        rw [hi]; exact (eI ⟨i.val, hlt⟩).property
      · exact absurd hi (Finset.notMem_empty _)
    · intro hx
      let k := eI.symm ⟨x, hx⟩
      refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hcard⟩, ?_⟩
      dsimp only [f]
      rw [dif_pos k.isLt]
      simp [k]
  have hle : ((Finset.univ : Finset (Finset (Fin n))).filter (fun I => I.card ≤ D)).card ≤
      (Finset.univ : Finset (Fin D → Option (Fin n))).card :=
    Finset.card_le_card_of_surjOn map_fn hsurj
  have hcard_fn : (Finset.univ : Finset (Fin D → Option (Fin n))).card = (n + 1) ^ D := by
    simp [Fintype.card_option]
  rw [hcard_fn] at hle
  exact_mod_cast hle

def inPhiRange {n p r : ℕ} (J₂ : Finset (Fin n)) (c : Fin n → Fin r → ℤ)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  ∃ (a : Fin n → ZMod p) (w : Fin r → ZMod p),
    (∀ x : Fin n → ZMod p, x ∈ V ↔ ∑ j : Fin n, x j * a j = 0) ∧
    (∀ j : Fin n, j ∉ J₂ → a j = ∑ i : Fin r, (c j i : ZMod p) * w i)

open Classical in
lemma sum_probAV_fixed_phi_le {n p k r : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hn : 1 ≤ n)
    (hk_le : k ≤ n * n) (J₂ : Finset (Fin n)) (c : Fin n → Fin r → ℤ) :
    let S_phi := (Audit.A2790.combGrassmannian n p k).filter (inPhiRange J₂ c)
    let D := r + J₂.card
    let M_val : ℝ := (2 : ℝ) ^ ((n : ℝ) - (k : ℝ) / (n : ℝ))
    ∑ V ∈ S_phi, Audit.A2790.probAV n p V ≤ ((n : ℝ) + 1) ^ D * M_val ^ D / M_val ^ n := by
  intro S_phi D M_val
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hM_ge1 : 1 ≤ M_val := by
    dsimp only [M_val]
    refine Real.one_le_rpow (by norm_num) ?_
    rw [sub_nonneg, div_le_iff₀ hn_pos]
    have : (k : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hk_le
    linarith
  have hM_pos : 0 < M_val := lt_of_lt_of_le zero_lt_one hM_ge1
  -- Define transpose linear map Φᵀ : (Fin n → ZMod p) →ₗ (Fin r → ZMod p) × (J₂ → ZMod p)
  let PhiT : (Fin n → ZMod p) →ₗ[ZMod p] ((Fin r → ZMod p) × (J₂ → ZMod p)) :=
    { toFun := fun x => (fun i => ∑ j ∈ Finset.univ \ J₂, x j * (c j i : ZMod p), fun j => x j.val)
      map_add' := fun x y => by
        ext i
        · simp only [Prod.fst_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        · simp only [Prod.snd_add, Pi.add_apply]
      map_smul' := fun s x => by
        ext i
        · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  -- Fundamental transpose dot-product identity
  have hdot : ∀ (x a : Fin n → ZMod p) (w : Fin r → ZMod p),
      (∀ j : Fin n, j ∉ J₂ → a j = ∑ i : Fin r, (c j i : ZMod p) * w i) →
      ∑ j : Fin n, x j * a j =
        (∑ i : Fin r, (PhiT x).1 i * w i) + (∑ j : J₂, (PhiT x).2 j * a j.val) := by
    intro x a w ha
    have hsplit : ∑ j : Fin n, x j * a j =
        (∑ j ∈ J₂, x j * a j) + (∑ j ∈ Finset.univ \ J₂, x j * a j) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      have hunion : J₂ ∪ (Finset.univ \ J₂) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      rw [hunion]
    rw [hsplit, add_comm]
    congr 1
    · have h1 : ∑ j ∈ Finset.univ \ J₂, x j * a j =
          ∑ j ∈ Finset.univ \ J₂, ∑ i : Fin r, x j * ((c j i : ZMod p) * w i) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hnj : j ∉ J₂ := (Finset.mem_sdiff.mp hj).2
        rw [ha j hnj, Finset.mul_sum]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = (∑ j ∈ Finset.univ \ J₂, x j * (c j i : ZMod p)) * w i
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    · exact (Finset.sum_coe_sort J₂ (fun j => x j * a j)).symm
  -- Total matrix set for S_phi
  let E_all : Finset (Fin n → Fin n → Bool) :=
    S_phi.biUnion fun V => (Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)
  have hsum_eq : ∑ V ∈ S_phi, Audit.A2790.probAV n p V = (E_all.card : ℝ) / (2 : ℝ) ^ (n * n) := by
    have hdisj : Set.PairwiseDisjoint (S_phi : Set _)
        (fun V => (Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)) := by
      intro V₁ _ V₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro M h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcard : E_all.card = ∑ V ∈ S_phi,
        ((Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)).card :=
      Finset.card_biUnion hdisj
    rw [hcard, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun V _ => ?_
    unfold Audit.A2790.probAV rowSpace
    congr 2
  -- Cover E_all by Good(I, f) over I with I.card <= D and f : I -> (Fin n -> Bool)
  let I_set : Finset (Finset (Fin n)) := (Finset.univ : Finset (Finset (Fin n))).filter (fun I => I.card ≤ D)
  let Good : ∀ (I : Finset (Fin n)), (I → (Fin n → Bool)) → Finset (Fin n → Fin n → Bool) :=
    fun I f => (Finset.univ : Finset (Fin n → Fin n → Bool)).filter fun M =>
      rowSpace n p M ∈ S_phi ∧
      (∀ i : I, M i.val = f i) ∧
      (∀ l : Fin n, PhiT (Audit.A2790.signVec (p := p) (M l)) ∈
        Submodule.span (ZMod p) (Set.range (fun i : I => PhiT (Audit.A2790.signVec (p := p) (f i)))))
  have hcover : E_all ⊆ I_set.biUnion (fun I => Finset.univ.biUnion (fun f : I → (Fin n → Bool) => Good I f)) := by
    intro M hM
    rcases Finset.mem_biUnion.mp hM with ⟨V, hV, hMV⟩
    have hrow : rowSpace n p M = V := (Finset.mem_filter.mp hMV).2
    let s_rows : Set ((Fin r → ZMod p) × (J₂ → ZMod p)) :=
      Set.range (fun l : Fin n => PhiT (Audit.A2790.signVec (p := p) (M l)))
    obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent (ZMod p) s_rows
    haveI : Finite t := Set.Finite.to_subtype (Set.toFinite t)
    haveI : Fintype t := Fintype.ofFinite t
    -- Pick a preimage index in Fin n for each element of t
    have hpre : ∀ y : t, ∃ l : Fin n, PhiT (Audit.A2790.signVec (p := p) (M l)) = y.val :=
      fun y => ht_sub y.property
    choose pre hpre_eq using hpre
    let I : Finset (Fin n) := Finset.univ.image pre
    have hI_card : I.card ≤ D := by
      have hcard_t : Fintype.card t ≤ Module.finrank (ZMod p) ((Fin r → ZMod p) × (J₂ → ZMod p)) :=
        ht_li.fintype_card_le_finrank
      have hfr : Module.finrank (ZMod p) ((Fin r → ZMod p) × (J₂ → ZMod p)) = D := by
        rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe]
      exact le_trans Finset.card_image_le (by simpa [Finset.card_univ, hfr] using hcard_t)
    let f : I → (Fin n → Bool) := fun i => M i.val
    refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI_card⟩,
      Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hrow.symm ▸ hV, fun _ => rfl, ?_⟩⟩⟩
    intro l
    have hmem_span : PhiT (Audit.A2790.signVec (p := p) (M l)) ∈ Submodule.span (ZMod p) t := by
      rw [ht_span]; exact Submodule.subset_span ⟨l, rfl⟩
    have ht_le : t ⊆ Set.range (fun i : I => PhiT (Audit.A2790.signVec (p := p) (f i))) := by
      intro y hy
      refine ⟨⟨pre ⟨y, hy⟩, Finset.mem_image_of_mem pre (Finset.mem_univ _)⟩, ?_⟩
      exact hpre_eq ⟨y, hy⟩
    exact Submodule.span_mono ht_le hmem_span
  -- Bound |Good I f| for each (I, f): at most ONE V0 can occur, so <= (2^(k/n))^(n - I.card)
  have hgood_card : ∀ (I : Finset (Fin n)) (f : I → (Fin n → Bool)),
      ((Good I f).card : ℝ) ≤ ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ))) ^ (n - I.card) := by
    intro I f
    rcases (Good I f).eq_empty_or_nonempty with hempty | ⟨M₀, hM₀⟩
    · rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
    · have ⟨_, hM₀_S, hM₀_f, hM₀_span⟩ := Finset.mem_filter.mp hM₀
      set V₀ := rowSpace n p M₀
      have hV₀_comb : V₀ ∈ Audit.A2790.combGrassmannian n p k := (Finset.mem_filter.mp hM₀_S).1
      have hV₀_nt : Audit.A2790.isNonTrivialHyperplane n p V₀ := (mem_combGrassmannian_iff.mp hV₀_comb).1
      have hV₀_card_le : (((Audit.A2790.pmCube n p).filter (· ∈ V₀)).card : ℝ) ≤
          (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) := (mem_combGrassmannian_iff.mp hV₀_comb).2.2
      -- Every M ∈ Good I f has rowSpace M = V₀!
      have hall_eq_V₀ : ∀ M ∈ Good I f, rowSpace n p M = V₀ := by
        intro M hM
        have ⟨_, hM_S, hM_f, _⟩ := Finset.mem_filter.mp hM
        set V := rowSpace n p M
        have hV_comb : V ∈ Audit.A2790.combGrassmannian n p k := (Finset.mem_filter.mp hM_S).1
        have hV_nt : Audit.A2790.isNonTrivialHyperplane n p V := (mem_combGrassmannian_iff.mp hV_comb).1
        obtain ⟨a, w, hV_iff, ha_phi⟩ := (Finset.mem_filter.mp hM_S).2
        -- Show V₀ ≤ V: for every l : Fin n, signVec (M₀ l) ∈ V
        have hle : V₀ ≤ V := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨l, rfl⟩
          change Audit.A2790.signVec (p := p) (M₀ l) ∈ V
          rw [hV_iff]
          have hmem_sp := hM₀_span l
          -- Linear functional L_wu (y) = ∑ i, y.1 i * w i + ∑ j, y.2 j * a j.val vanishes on range(PhiT ∘ signVec ∘ f)
          let L_wu : ((Fin r → ZMod p) × (J₂ → ZMod p)) →ₗ[ZMod p] ZMod p :=
            { toFun := fun y => (∑ i : Fin r, y.1 i * w i) + (∑ j : J₂, y.2 j * a j.val)
              map_add' := fun y₁ y₂ => by
                simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
              map_smul' := fun s y => by
                simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                  mul_add, Finset.mul_sum]
                congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring }
          have hker_gen : Set.range (fun i : I => PhiT (Audit.A2790.signVec (p := p) (f i))) ⊆
              (LinearMap.ker L_wu : Set _) := by
            rintro _ ⟨i, rfl⟩
            change L_wu (PhiT (Audit.A2790.signVec (p := p) (f i))) = 0
            dsimp only [L_wu, LinearMap.coe_mk, AddHom.coe_mk]
            rw [← hdot _ a w ha_phi, ← hV_iff, ← hM_f i]
            exact Submodule.subset_span (Set.mem_range_self i.val)
          have hle_ker : Submodule.span (ZMod p) (Set.range (fun i : I => PhiT (Audit.A2790.signVec (p := p) (f i)))) ≤
              LinearMap.ker L_wu := Submodule.span_le.mpr hker_gen
          have h0 : L_wu (PhiT (Audit.A2790.signVec (p := p) (M₀ l))) = 0 := hle_ker hmem_sp
          rw [hdot _ a w ha_phi]
          exact h0
        exact (Submodule.eq_of_le_of_finrank_eq hle (hV₀_nt.1.trans hV_nt.1.symm)).symm
      -- Map Good I f injectively into (Finset.univ \ I) → {b : Fin n → Bool | signVec b ∈ V₀}
      let B_V₀ : Finset (Fin n → Bool) := Finset.univ.filter (fun b => Audit.A2790.signVec (p := p) b ∈ V₀)
      have hB_card : B_V₀.card ≤ ((Audit.A2790.pmCube n p).filter (· ∈ V₀)).card := by
        refine Finset.card_le_card_of_injOn (fun b => Audit.A2790.signVec (p := p) b) ?_ ?_
        · intro b hb
          refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hb).2⟩
          simp only [Audit.A2790.pmCube, Finset.mem_filter, Finset.mem_univ, true_and, Audit.A2790.signVec]
          intro j; cases b j <;> simp
        · intro b₁ _ b₂ _ heq; exact signVec_injective hp3 heq
      let Out : Finset (↥(Finset.univ \ I) → (Fin n → Bool)) := Fintype.piFinset fun _ => B_V₀
      have hinj : (Good I f).card ≤ Out.card := by
        refine Finset.card_le_card_of_injOn (fun M (l : ↥(Finset.univ \ I)) => M l.val) ?_ ?_
        · intro M hM
          refine Fintype.mem_piFinset.mpr fun l => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hall_eq_V₀ M hM]
          exact Submodule.subset_span (Set.mem_range_self l.val)
        · intro M₁ hM₁ M₂ hM₂ heq
          have hf1 := (Finset.mem_filter.mp hM₁).2.2.1
          have hf2 := (Finset.mem_filter.mp hM₂).2.2.1
          funext l
          by_cases hl : l ∈ I
          · exact (hf1 ⟨l, hl⟩).trans (hf2 ⟨l, hl⟩).symm
          · exact congrFun heq ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hl⟩⟩
      have hOut_card : Out.card = B_V₀.card ^ (n - I.card) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have h1 : ((Good I f).card : ℝ) ≤ (B_V₀.card : ℝ) ^ (n - I.card) := by
        exact_mod_cast (le_trans hinj (le_of_eq hOut_card))
      have h2 : (B_V₀.card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) :=
        le_trans (by exact_mod_cast hB_card) hV₀_card_le
      exact le_trans h1 (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _)
  -- Combine union bound over I ∈ I_set and f : I → (Fin n → Bool)
  have hE_le : (E_all.card : ℝ) ≤
      ∑ I ∈ I_set, ((2 : ℝ) ^ n) ^ I.card * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ))) ^ (n - I.card) := by
    have hnat : E_all.card ≤ ∑ I ∈ I_set, ∑ f : I → (Fin n → Bool), (Good I f).card :=
      le_trans (Finset.card_le_card hcover)
        (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun I _ => Finset.card_biUnion_le))
    have hreal : (E_all.card : ℝ) ≤ ∑ I ∈ I_set, ∑ f : I → (Fin n → Bool), ((Good I f).card : ℝ) := by
      exact_mod_cast hnat
    refine le_trans hreal (Finset.sum_le_sum fun I _ => ?_)
    calc ∑ f : I → (Fin n → Bool), ((Good I f).card : ℝ)
        ≤ ∑ _f : I → (Fin n → Bool), ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ))) ^ (n - I.card) :=
          Finset.sum_le_sum fun f _ => hgood_card I f
      _ = ((Fintype.card (I → (Fin n → Bool)) : ℕ) : ℝ) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ))) ^ (n - I.card) := by
          simp [Finset.sum_const]
      _ = ((2 : ℝ) ^ n) ^ I.card * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ))) ^ (n - I.card) := by
          simp [Fintype.card_pi, Fintype.card_bool, Fintype.card_coe]
  rw [hsum_eq]
  have hterm_div : ∀ I ∈ I_set,
      (((2 : ℝ) ^ n) ^ I.card * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ))) ^ (n - I.card)) / (2 : ℝ) ^ (n * n) ≤
        M_val ^ D / M_val ^ n := by
    intro I hI
    have hI_le_n : I.card ≤ n := le_trans (Finset.card_le_univ I) (by simp)
    have hI_le_D : I.card ≤ D := (Finset.mem_filter.mp hI).2
    have h2nn : (2 : ℝ) ^ (n * n) = ((2 : ℝ) ^ n) ^ I.card * ((2 : ℝ) ^ n) ^ (n - I.card) := by
      rw [← pow_add, Nat.add_sub_of_le hI_le_n, ← pow_mul]
    rw [h2nn, mul_div_mul_left _ _ (by positivity : ((2 : ℝ) ^ n) ^ I.card ≠ 0), ← div_pow]
    have hratio : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) / (2 : ℝ) ^ n = M_val⁻¹ := by
      dsimp only [M_val]
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    rw [hratio, inv_pow]
    have hsplit_M : M_val ^ n = M_val ^ I.card * M_val ^ (n - I.card) := by
      rw [← pow_add, Nat.add_sub_of_le hI_le_n]
    have hrewrite : (M_val ^ (n - I.card))⁻¹ = M_val ^ I.card / M_val ^ n := by
      rw [hsplit_M]; field_simp [hM_pos.ne']
    rw [hrewrite]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hM_ge1 hI_le_D) (by positivity)
  calc (E_all.card : ℝ) / (2 : ℝ) ^ (n * n)
      ≤ (∑ I ∈ I_set, ((2 : ℝ) ^ n) ^ I.card * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ))) ^ (n - I.card)) /
          (2 : ℝ) ^ (n * n) := div_le_div_of_nonneg_right hE_le (by positivity)
    _ = ∑ I ∈ I_set, (((2 : ℝ) ^ n) ^ I.card * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ))) ^ (n - I.card)) /
          (2 : ℝ) ^ (n * n) := Finset.sum_div _ _ _
    _ ≤ ∑ _I ∈ I_set, (M_val ^ D / M_val ^ n) := Finset.sum_le_sum hterm_div
    _ = (I_set.card : ℝ) * (M_val ^ D / M_val ^ n) := by simp
    _ ≤ ((n : ℝ) + 1) ^ D * (M_val ^ D / M_val ^ n) :=
        mul_le_mul_of_nonneg_right card_finset_card_le (by positivity)
    _ = ((n : ℝ) + 1) ^ D * M_val ^ D / M_val ^ n := by ring

def hasSparseNormal (n p : ℕ) (V : Submodule (ZMod p) (Fin n → ZMod p)) (m : ℕ) : Prop :=
  ∃ a : Fin n → ZMod p, (∃ j, a j ≠ 0) ∧
    (Finset.univ.filter (fun j => a j ≠ 0)).card ≤ m ∧
    ∀ x ∈ V, ∑ j : Fin n, x j * a j = 0

open Classical in
lemma sparse_hyperplanes_bound {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hp3 : 3 ≤ p) :
    ∑ k ∈ Finset.Icc n (n * n),
      ∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter (fun V => hasSparseNormal n p V (n / 625)),
        Audit.A2790.probAV n p V ≤
      (n : ℝ) * (2 : ℝ) ^ (((n / 625 : ℕ) : ℤ) - (n : ℤ)) *
        ((1 + 1 / 100 : ℝ) ^ n / (1 / 100 : ℝ) ^ (n / 625)) := by
  set m := n / 625
  let E_sparse := (Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M =>
    ∃ a : Fin n → ZMod p, (∃ j, a j ≠ 0) ∧
      (Finset.univ.filter (fun j => a j ≠ 0)).card ≤ m ∧
      ∀ i : Fin n, ∑ j : Fin n, Audit.A2790.signVec (p := p) (M i) j * a j = 0)
  let K_all := Finset.Icc n (n * n)
  have hdisj_k : Set.PairwiseDisjoint (K_all : Set ℕ) (fun k => Audit.A2790.combGrassmannian n p k) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro V hV1 hV2
    rw [mem_combGrassmannian_iff] at hV1 hV2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (k₁ : ℝ) / (n : ℝ) ≤ (k₂ : ℝ) / (n : ℝ) - 1 / (n : ℝ) := by
        rw [← sub_div, div_le_div_iff_of_pos_right hn_pos]
        have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast (show k₁ + 1 ≤ k₂ from hlt)
        linarith
      have hpow := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hle
      linarith [hV1.2.2, hV2.2.1]
    · have hle : (k₂ : ℝ) / (n : ℝ) ≤ (k₁ : ℝ) / (n : ℝ) - 1 / (n : ℝ) := by
        rw [← sub_div, div_le_div_iff_of_pos_right hn_pos]
        have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast (show k₂ + 1 ≤ k₁ from hgt)
        linarith
      have hpow := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hle
      linarith [hV2.2.2, hV1.2.1]
  have hsum_card : ∑ k ∈ K_all,
      ∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter (fun V => hasSparseNormal n p V m),
        ((Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)).card ≤
      E_sparse.card := by
    have hV_disj : ∀ k, Set.PairwiseDisjoint
        (((Audit.A2790.combGrassmannian n p k).filter (fun V => hasSparseNormal n p V m)) : Set _)
        (fun V => (Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)) := by
      intro _ V₁ _ V₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro M h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have h1 : ∀ k, ∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter (fun V => hasSparseNormal n p V m),
        ((Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)).card =
        (((Audit.A2790.combGrassmannian n p k).filter (fun V => hasSparseNormal n p V m)).biUnion fun V =>
          (Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)).card :=
      fun k => (Finset.card_biUnion (hV_disj k)).symm
    simp_rw [h1]
    have hK_disj : Set.PairwiseDisjoint (K_all : Set ℕ) (fun k =>
        ((Audit.A2790.combGrassmannian n p k).filter (fun V => hasSparseNormal n p V m)).biUnion fun V =>
          (Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro M h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨V₁, hV1, hM1⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨V₂, hV2, hM2⟩
      have hEq : V₁ = V₂ := (Finset.mem_filter.mp hM1).2.symm.trans (Finset.mem_filter.mp hM2).2
      subst hEq
      exact Finset.disjoint_left.mp (hdisj_k hk₁ hk₂ hne) (Finset.mem_filter.mp hV1).1 (Finset.mem_filter.mp hV2).1
    rw [← Finset.card_biUnion hK_disj]
    refine Finset.card_le_card ?_
    intro M hM
    rcases Finset.mem_biUnion.mp hM with ⟨k, _, hM'⟩
    rcases Finset.mem_biUnion.mp hM' with ⟨V, hV, hMV⟩
    obtain ⟨a, ha_nz, ha_card, ha_orth⟩ := (Finset.mem_filter.mp hV).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha_nz, ha_card, fun i => ha_orth _ ?_⟩
    rw [← (Finset.mem_filter.mp hMV).2]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hcast : ∑ k ∈ K_all,
      ∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter (fun V => hasSparseNormal n p V m),
        Audit.A2790.probAV n p V ≤ (E_sparse.card : ℝ) / (2 : ℝ) ^ (n * n) := by
    have h1 : (∑ k ∈ K_all,
        ∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter (fun V => hasSparseNormal n p V m),
          (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun M => rowSpace n p M = V)).card : ℝ)) ≤
        (E_sparse.card : ℝ) := by exact_mod_cast hsum_card
    have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n * n))
    rw [Finset.sum_div] at hdiv
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) hdiv
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun V _ => ?_
    unfold Audit.A2790.probAV rowSpace
    congr 2
  have hsp := sparse_kernel_prob_le (n := n) (p := p) hp3 m (Nat.div_le_self n 625)
  have hbt := binomial_tail_le n m (t := 1 / 100) (by norm_num) (by norm_num)
  exact le_trans hcast (le_trans hsp (mul_le_mul_of_nonneg_left hbt (by positivity)))

lemma cube_le_two_pow : ∀ k : ℕ, 10 ≤ k → k ^ 3 ≤ 2 ^ k
  | 0, h => by omega
  | k + 1, h => by
    by_cases hk10 : k < 10
    · have : k + 1 = 10 := by omega
      rw [this]; decide
    · have hk10' : 10 ≤ k := by omega
      have ih := cube_le_two_pow k hk10'
      have hsq : 10 * k ≤ k ^ 2 := by nlinarith
      have h2 : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith
      rw [show 2 ^ (k + 1) = 2 * 2 ^ k by ring]
      exact le_trans h2 (Nat.mul_le_mul_left 2 ih)

lemma poly_le_two_pow (d C : ℕ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((n + C : ℕ) : ℝ) ^ d ≤ (2 : ℝ) ^ n := by
  by_cases hd0 : d = 0
  · subst hd0; exact ⟨0, fun n _ => by simp [one_le_pow₀]⟩
  · refine ⟨max (10 * d) (max (4 * d ^ 2) (2 * C + 2)), fun n hn => ?_⟩
    set k := n / d
    have hk10 : 10 ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr (by have := le_trans (le_max_left _ _) hn; linarith)
    have hkd : 2 * d ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      have h4 : 4 * d ^ 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have h24 : 2 * d * d ≤ 4 * d ^ 2 := by nlinarith
      exact le_trans h24 h4)
    have hkn : n ≤ k ^ 2 := by
      have hdiv : n < k * d + d := Nat.lt_div_mul_add (a := n) (b := d) (by omega)
      nlinarith
    have hnc : n + C ≤ k ^ 3 := by
      have hC : C ≤ n := by have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn; omega
      have h2n : 2 * n ≤ k ^ 3 := by
        calc 2 * n ≤ 2 * k ^ 2 := by omega
          _ ≤ k * k ^ 2 := by nlinarith
          _ = k ^ 3 := by ring
      omega
    have h2k : n + C ≤ 2 ^ k := le_trans hnc (cube_le_two_pow k hk10)
    have hpow : (n + C) ^ d ≤ 2 ^ n := by
      calc (n + C) ^ d ≤ (2 ^ k) ^ d := Nat.pow_le_pow_left h2k d
        _ = 2 ^ (k * d) := (pow_mul 2 k d).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self n d)
    exact_mod_cast hpow

lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

lemma finset_sum_union_le {ι : Type*} [DecidableEq ι] (s₁ s₂ : Finset ι) (f : ι → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

lemma finset_sum_biUnion_le {α ι : Type*} [DecidableEq α] [DecidableEq ι] (s : Finset α) (g : α → Finset ι)
    (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion g, f x ≤ ∑ a ∈ s, ∑ x ∈ g a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [finset_sum_union_le (g a) (s.biUnion g) f hf, ih]

open Classical in
lemma exceptional_hyperplane_encoding {n p k d_max b₂ t E_max C_log : ℕ} [Fact p.Prime]
    {ε₂ C C_F B_bound ρ₂ L M_val : ℝ}
    (hn4 : 4 ≤ n) (hb2_n : 10000 * (b₂ + 1) ≤ n) (hp_fact : 2 * n.factorial < p)
    (hε₂_pos : 0 < ε₂) (hε₂_le1 : ε₂ ≤ 1)
    (hC_pos : 0 < C) (hC_F_ge1 : 1 ≤ C_F) (hL_pos : 0 < L) (hL_eq : L = 2 * Real.log (1 / ε₂))
    (hb₂_eq : b₂ = Nat.floor (10000 * L))
    (hB_ge : (5 : ℝ) ^ d_max * C_F * C ≤ B_bound)
    (hM_pos : 0 < M_val) (hM_le_2n : M_val ≤ (2 : ℝ) ^ n)
    (hρ₂_pos : 0 < ρ₂) (hρ₂_eq : ρ₂ = 40 * Real.sqrt L / Real.sqrt (n : ℝ))
    (ht_pos : 1 ≤ t) (ht_le : (t : ℝ) ≤ 1 / (100 * ρ₂))
    (hC_log : Nat.ceil (C_F * C) ≤ C_log - 1) (hC_log_pos : 1 ≤ C_log) (hE_max : E_max = n + C_log)
    {V : Submodule (ZMod p) (Fin n → ZMod p)}
    (hV_comb : V ∈ Audit.A2790.combGrassmannian n p k)
    (hV_not_sp : ¬ hasSparseNormal n p V (n / 625))
    (hgap : ∀ a : Fin n → ZMod p, (∀ x : Fin n → ZMod p, x ∈ V ↔ ∑ j : Fin n, x j * a j = 0) →
      let A := Audit.A2790.bohrSet (Audit.A2790.spectrum a ε₂)
      (A.card : ℝ) ≤ C * M_val ∧
      ∃ (r : ℕ) (M_box : Fin r → ℕ) (w : Fin r → ZMod p),
        r ≤ d_max ∧
        (∀ z ∈ A, ∃ y : Fin r → ℤ, (∀ i, |y i| ≤ (M_box i : ℤ)) ∧ z = ∑ i, (y i : ZMod p) * w i) ∧
        (∀ y₁ y₂ : Fin r → ℤ, (∀ i, |y₁ i| ≤ 2 * (M_box i : ℤ)) → (∀ i, |y₂ i| ≤ 2 * (M_box i : ℤ)) →
          ∑ i, (y₁ i : ZMod p) * w i = ∑ i, (y₂ i : ZMod p) * w i → y₁ = y₂) ∧
        (∏ i : Fin r, (2 * (M_box i : ℝ) + 1)) ≤ C_F * (A.card : ℝ)) :
    ∃ r ∈ Finset.range (d_max + 1),
      ∃ e ∈ (Fintype.piFinset fun _ : Fin r => Finset.range (E_max + 1)).filter (fun e =>
        (∃ i₀ : Fin r, t ≤ 2 ^ (e i₀)) ∧
        (∏ i : Fin r, (2 * ((2 ^ (e i) : ℕ) : ℝ) + 1)) ≤ B_bound * M_val),
      ∃ lab ∈ (Finset.univ : Finset (Fin n → Fin 3)).filter (fun lab =>
        (Finset.univ.filter (fun j : Fin n => lab j = 1)).card ≤ n / 1600 ∧
        (Finset.univ.filter (fun j : Fin n => lab j = 2)).card ≤ b₂),
      ∃ c ∈ Fintype.piFinset (fun j : Fin n =>
        if lab j = 0 then Fintype.piFinset (fun i : Fin r => Finset.Icc (-((2 ^ (e i) / t : ℕ) : ℤ)) ((2 ^ (e i) / t : ℕ) : ℤ))
        else if lab j = 1 then Fintype.piFinset (fun i : Fin r => Finset.Icc (-((2 ^ (e i) : ℕ) : ℤ)) ((2 ^ (e i) : ℕ) : ℤ))
        else {(0 : Fin r → ℤ)}),
      V ∈ (Audit.A2790.combGrassmannian n p k).filter
        (inPhiRange (Finset.univ.filter (fun j => lab j = 2)) c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hV_nt := (mem_combGrassmannian_iff.mp hV_comb).1
  obtain ⟨a_int, ha_nz, hV_iff_int, _⟩ := hyperplane_integer_normal (by omega) hp_fact V hV_nt
  let a : Fin n → ZMod p := fun j => (a_int j : ZMod p)
  have hV_iff : ∀ x : Fin n → ZMod p, x ∈ V ↔ ∑ j : Fin n, x j * a j = 0 := hV_iff_int
  set Λ := Audit.A2790.spectrum a ε₂
  set A := Audit.A2790.bohrSet Λ
  obtain ⟨hA_le_CM, r, M_box, w, hr_le, hA_in, hprop, hbox_le⟩ := hgap a hV_iff
  have hsum_bohr : ∑ j : Fin n, (Audit.A2790.bohrNorm Λ (a j)) ^ 2 ≤ L := by
    rw [hL_eq]; exact bohrNorm_sum_sq_le a hε₂_pos hε₂_le1
  let lab : Fin n → Fin 3 := fun j =>
    if Audit.A2790.bohrNorm Λ (a j) ≤ ρ₂ then 0
    else if Audit.A2790.bohrNorm Λ (a j) ≤ 1 / 100 then 1
    else 2
  have hJ1_card : (Finset.univ.filter (fun j : Fin n => lab j = 1)).card ≤ n / 1600 := by
    set J1 := Finset.univ.filter (fun j : Fin n => lab j = 1)
    have h1 : (J1.card : ℝ) * ρ₂ ^ 2 ≤ L := by
      calc (J1.card : ℝ) * ρ₂ ^ 2
          = ∑ _j ∈ J1, ρ₂ ^ 2 := by simp
        _ ≤ ∑ j ∈ J1, (Audit.A2790.bohrNorm Λ (a j)) ^ 2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hlab := (Finset.mem_filter.mp hj).2
            have hgt : ρ₂ < Audit.A2790.bohrNorm Λ (a j) := by
              dsimp only [lab] at hlab
              by_contra hle; push Not at hle; simp [hle] at hlab
            exact pow_le_pow_left₀ hρ₂_pos.le hgt.le 2
        _ ≤ ∑ j : Fin n, (Audit.A2790.bohrNorm Λ (a j)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        _ ≤ L := hsum_bohr
    have hρsq : ρ₂ ^ 2 = 1600 * L / (n : ℝ) := by
      rw [hρ₂_eq, div_pow, mul_pow, Real.sq_sqrt hL_pos.le, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    rw [hρsq] at h1
    have hmul : (J1.card : ℝ) * 1600 ≤ (n : ℝ) := by
      have h2 : (J1.card : ℝ) * (1600 * L) ≤ L * (n : ℝ) := by
        have := (mul_div_assoc (J1.card : ℝ) (1600 * L) (n : ℝ)).symm ▸ h1
        rwa [div_le_iff₀ hn_pos] at this
      nlinarith [hL_pos]
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by exact_mod_cast hmul)
  have hJ2_card : (Finset.univ.filter (fun j : Fin n => lab j = 2)).card ≤ b₂ := by
    set J2 := Finset.univ.filter (fun j : Fin n => lab j = 2)
    have h1 : (J2.card : ℝ) * (1 / 100 : ℝ) ^ 2 ≤ L := by
      calc (J2.card : ℝ) * (1 / 100 : ℝ) ^ 2
          = ∑ _j ∈ J2, (1 / 100 : ℝ) ^ 2 := by simp
        _ ≤ ∑ j ∈ J2, (Audit.A2790.bohrNorm Λ (a j)) ^ 2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hlab := (Finset.mem_filter.mp hj).2
            have hgt : 1 / 100 < Audit.A2790.bohrNorm Λ (a j) := by
              dsimp only [lab] at hlab
              by_contra hle; push Not at hle
              split_ifs at hlab
              · exact absurd hlab (by decide)
              · exact absurd hlab (by decide)
            exact pow_le_pow_left₀ (by norm_num) hgt.le 2
        _ ≤ ∑ j : Fin n, (Audit.A2790.bohrNorm Λ (a j)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        _ ≤ L := hsum_bohr
    rw [hb₂_eq]
    exact Nat.le_floor (by linarith)
  have hJ0_rep : ∀ j : Fin n, lab j = 0 →
      ∃ y : Fin r → ℤ, (∀ i, |y i| ≤ ((M_box i / t : ℕ) : ℤ)) ∧ a j = ∑ i, (y i : ZMod p) * w i := by
    intro j hj
    have hbn : Audit.A2790.bohrNorm Λ (a j) ≤ ρ₂ := by
      dsimp only [lab] at hj
      split_ifs at hj with h1 h2
      · exact h1
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    refine small_bohr_shrunk_box hprop ht_pos fun m hm => ?_
    have hmemA : (m : ZMod p) * a j ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 := bohrNorm_natMul_le Λ (a j) m
      have hm_le : (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast hm
      calc Audit.A2790.bohrNorm Λ ((m : ZMod p) * a j)
          ≤ (m : ℝ) * Audit.A2790.bohrNorm Λ (a j) := h1
        _ ≤ (t : ℝ) * ρ₂ := mul_le_mul hm_le hbn (Real.sqrt_nonneg _) (Nat.cast_nonneg t)
        _ ≤ (1 / (100 * ρ₂)) * ρ₂ := mul_le_mul_of_nonneg_right ht_le hρ₂_pos.le
        _ = 1 / 100 := by field_simp [hρ₂_pos.ne']
    exact hA_in _ hmemA
  have hJ1_rep : ∀ j : Fin n, lab j = 1 →
      ∃ y : Fin r → ℤ, (∀ i, |y i| ≤ (M_box i : ℤ)) ∧ a j = ∑ i, (y i : ZMod p) * w i := by
    intro j hj
    have hbn : Audit.A2790.bohrNorm Λ (a j) ≤ 1 / 100 := by
      dsimp only [lab] at hj
      split_ifs at hj with h1 h2
      · exact absurd hj (by decide)
      · exact h2
      · exact absurd hj (by decide)
    exact hA_in _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbn⟩)
  have hex_j0_nz : ∃ j₀ : Fin n, lab j₀ = 0 ∧ a j₀ ≠ 0 := by
    have hsupp_gt : n / 625 < (Finset.univ.filter (fun j : Fin n => a j ≠ 0)).card := by
      by_contra hle; push Not at hle
      exact hV_not_sp ⟨a, ha_nz, hle, fun x hx => (hV_iff x).mp hx⟩
    have hJ12_lt : (Finset.univ.filter (fun j : Fin n => lab j = 1)).card +
        (Finset.univ.filter (fun j : Fin n => lab j = 2)).card ≤ n / 625 := by omega
    by_contra hall; push Not at hall
    have hsub : Finset.univ.filter (fun j : Fin n => a j ≠ 0) ⊆
        (Finset.univ.filter (fun j : Fin n => lab j = 1)) ∪
        (Finset.univ.filter (fun j : Fin n => lab j = 2)) := by
      intro j hj
      have hne : a j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hlab_ne0 : lab j ≠ 0 := fun h0 => hne (hall j h0)
      rcases fin3_cases (lab j) with h0 | h1 | h2
      · exact absurd h0 hlab_ne0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  obtain ⟨j_star, hj_star_0, hj_star_nz⟩ := hex_j0_nz
  obtain ⟨y_star, hy_star_le, hy_star_eq⟩ := hJ0_rep j_star hj_star_0
  have hex_i0_M : ∃ i₀ : Fin r, t ≤ M_box i₀ := by
    have hex_nz : ∃ i₀ : Fin r, y_star i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      apply hj_star_nz
      rw [hy_star_eq]
      exact Finset.sum_eq_zero fun i _ => by rw [hall i, Int.cast_zero, zero_mul]
    obtain ⟨i₀, hi₀⟩ := hex_nz
    have h1 : (1 : ℤ) ≤ ((M_box i₀ / t : ℕ) : ℤ) := le_trans (Int.one_le_abs hi₀) (hy_star_le i₀)
    have hnat : 1 ≤ M_box i₀ / t := by exact_mod_cast h1
    have htM : 1 * t ≤ M_box i₀ := (Nat.le_div_iff_mul_le (by omega)).mp hnat
    exact ⟨i₀, by omega⟩
  let e : Fin r → ℕ := fun i => Nat.log 2 (M_box i) + 1
  have hM_le_2e : ∀ i : Fin r, M_box i ≤ 2 ^ (e i) := fun i =>
    le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M_box i))
  have h2e_le : ∀ i : Fin r, 2 * ((2 ^ (e i) : ℕ) : ℝ) + 1 ≤ 5 * (2 * (M_box i : ℝ) + 1) := by
    intro i
    by_cases h0 : M_box i = 0
    · simp [e, h0]; norm_num
    · have hle : 2 ^ Nat.log 2 (M_box i) ≤ M_box i := Nat.pow_log_le_self 2 h0
      have hle2 : 2 ^ (e i) ≤ 2 * M_box i := by dsimp only [e]; rw [pow_succ']; omega
      have hle2r : ((2 ^ (e i) : ℕ) : ℝ) ≤ 2 * (M_box i : ℝ) := by exact_mod_cast hle2
      linarith
  have he_le_Emax : ∀ i : Fin r, e i ≤ E_max := by
    intro i
    have hMi_le_prod : (M_box i : ℝ) ≤ ∏ l : Fin r, (2 * (M_box l : ℝ) + 1) := by
      have h1 : (2 * (M_box i : ℝ) + 1) * 1 ≤ (2 * (M_box i : ℝ) + 1) *
          ∏ l ∈ Finset.univ.erase i, (2 * (M_box l : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left
          (finset_one_le_prod_real _ _ fun l _ => by linarith [Nat.cast_nonneg (α := ℝ) (M_box l)])
          (by positivity)
      rw [mul_one, Finset.mul_prod_erase Finset.univ (fun l : Fin r => 2 * (M_box l : ℝ) + 1) (Finset.mem_univ i)] at h1
      linarith
    have hMi_le : (M_box i : ℝ) ≤ C_F * C * (2 : ℝ) ^ n := by
      have hA2 : (A.card : ℝ) ≤ C * (2 : ℝ) ^ n := le_trans hA_le_CM (mul_le_mul_of_nonneg_left hM_le_2n hC_pos.le)
      have h1 := le_trans hMi_le_prod hbox_le
      nlinarith [hC_F_ge1]
    have hMi_nat : M_box i ≤ 2 ^ (n + C_log - 1) := by
      have hceil : C_F * C ≤ (Nat.ceil (C_F * C) : ℝ) := Nat.le_ceil _
      have hlt2 : Nat.ceil (C_F * C) ≤ 2 ^ (C_log - 1) := le_trans hC_log (le_of_lt Nat.lt_two_pow_self)
      have h1 : (M_box i : ℝ) ≤ (2 : ℝ) ^ (n + (C_log - 1)) := by
        rw [pow_add]
        have h2 : (Nat.ceil (C_F * C) : ℝ) ≤ (2 : ℝ) ^ (C_log - 1) := by exact_mod_cast hlt2
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
      have h1' : M_box i ≤ 2 ^ (n + (C_log - 1)) := by exact_mod_cast h1
      have heq : n + (C_log - 1) = n + C_log - 1 := by omega
      rwa [heq] at h1'
    have hlog_le : Nat.log 2 (M_box i) ≤ n + C_log - 1 := by
      have h1 := Nat.log_mono_right (b := 2) hMi_nat
      rwa [Nat.log_pow (by decide : 1 < 2)] at h1
    dsimp only [e]; omega
  have he_mem : e ∈ (Fintype.piFinset fun _ : Fin r => Finset.range (E_max + 1)).filter (fun e =>
      (∃ i₀ : Fin r, t ≤ 2 ^ (e i₀)) ∧
      (∏ i : Fin r, (2 * ((2 ^ (e i) : ℕ) : ℝ) + 1)) ≤ B_bound * M_val) := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (by have := he_le_Emax i; omega),
      ?_, ?_⟩
    · obtain ⟨i₀, hi₀⟩ := hex_i0_M
      exact ⟨i₀, le_trans hi₀ (hM_le_2e i₀)⟩
    · calc ∏ i : Fin r, (2 * ((2 ^ (e i) : ℕ) : ℝ) + 1)
          ≤ ∏ i : Fin r, (5 * (2 * (M_box i : ℝ) + 1)) :=
            finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => by positivity) fun i _ => h2e_le i
        _ = (5 : ℝ) ^ r * ∏ i : Fin r, (2 * (M_box i : ℝ) + 1) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (5 : ℝ) ^ d_max * (C_F * (A.card : ℝ)) :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) hr_le) hbox_le
              (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
        _ ≤ (5 : ℝ) ^ d_max * (C_F * (C * M_val)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA_le_CM (le_trans zero_le_one hC_F_ge1)) (by positivity)
        _ = ((5 : ℝ) ^ d_max * C_F * C) * M_val := by ring
        _ ≤ B_bound * M_val := mul_le_mul_of_nonneg_right hB_ge hM_pos.le
  have hc_ex : ∀ j : Fin n, ∃ cj : Fin r → ℤ,
      (cj ∈ if lab j = 0 then Fintype.piFinset (fun i : Fin r => Finset.Icc (-((2 ^ (e i) / t : ℕ) : ℤ)) ((2 ^ (e i) / t : ℕ) : ℤ))
        else if lab j = 1 then Fintype.piFinset (fun i : Fin r => Finset.Icc (-((2 ^ (e i) : ℕ) : ℤ)) ((2 ^ (e i) : ℕ) : ℤ))
        else {(0 : Fin r → ℤ)}) ∧
      (lab j ≠ 2 → a j = ∑ i : Fin r, (cj i : ZMod p) * w i) := by
    intro j
    by_cases h0 : lab j = 0
    · obtain ⟨y, hy_le, hy_eq⟩ := hJ0_rep j h0
      refine ⟨y, ?_, fun _ => hy_eq⟩
      simp only [h0, ↓reduceIte]
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp ?_)
      have hdiv : M_box i / t ≤ 2 ^ (e i) / t := Nat.div_le_div_right (hM_le_2e i)
      exact le_trans (hy_le i) (by exact_mod_cast hdiv)
    · by_cases h1 : lab j = 1
      · obtain ⟨y, hy_le, hy_eq⟩ := hJ1_rep j h1
        refine ⟨y, ?_, fun _ => hy_eq⟩
        simp only [h0, h1, ↓reduceIte]
        refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp ?_)
        exact le_trans (hy_le i) (by exact_mod_cast hM_le_2e i)
      · have h2 : lab j = 2 := by
          rcases fin3_cases (lab j) with h | h | h
          · exact absurd h h0
          · exact absurd h h1
          · exact h
        refine ⟨0, ?_, fun h => absurd h2 h⟩
        rw [if_neg h0, if_neg h1]; exact Finset.mem_singleton_self _
  choose c hc_mem hc_eq using hc_ex
  refine ⟨r, Finset.mem_range.mpr (by omega), e, he_mem, lab,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ1_card, hJ2_card⟩,
    c, Fintype.mem_piFinset.mpr hc_mem, ?_⟩
  refine Finset.mem_filter.mpr ⟨hV_comb, a, w, hV_iff, fun j hj => ?_⟩
  have hne2 : lab j ≠ 2 := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  exact hc_eq j hne2

open Classical in
lemma regime3b_fixed_relab_bound {n p k r d_max b₂ D_max t : ℕ} [Fact p.Prime]
    {B_bound M_val : ℝ}
    (hp3 : 3 ≤ p) (hn1 : 1 ≤ n) (hk_le : k ≤ n * n)
    (hr_le : r ≤ d_max) (hD_eq : D_max = d_max + b₂)
    (hB_ge1 : 1 ≤ B_bound) (hM_ge1 : 1 ≤ M_val) (hM_le_43 : M_val ≤ (4 / 3 : ℝ) ^ n)
    (hM_eq : M_val = (2 : ℝ) ^ ((n : ℝ) - (k : ℝ) / (n : ℝ)))
    (ht_ge2 : 2 ≤ t) (hb2_n : 10000 * (b₂ + 1) ≤ n)
    (e : Fin r → ℕ) (hex_i0 : ∃ i₀ : Fin r, t ≤ 2 ^ (e i₀))
    (he_box : (∏ i : Fin r, (2 * ((2 ^ (e i) : ℕ) : ℝ) + 1)) ≤ B_bound * M_val)
    (lab : Fin n → Fin 3)
    (hlab1 : (Finset.univ.filter (fun j : Fin n => lab j = 1)).card ≤ n / 1600)
    (hlab2 : (Finset.univ.filter (fun j : Fin n => lab j = 2)).card ≤ b₂) :
    let Box0 : Finset (Fin r → ℤ) :=
      Fintype.piFinset fun i : Fin r => Finset.Icc (-((2 ^ (e i) / t : ℕ) : ℤ)) ((2 ^ (e i) / t : ℕ) : ℤ)
    let Box1 : Finset (Fin r → ℤ) :=
      Fintype.piFinset fun i : Fin r => Finset.Icc (-((2 ^ (e i) : ℕ) : ℤ)) ((2 ^ (e i) : ℕ) : ℤ)
    let C_set : Finset (Fin n → Fin r → ℤ) :=
      Fintype.piFinset fun j : Fin n =>
        if lab j = 0 then Box0 else if lab j = 1 then Box1 else {(0 : Fin r → ℤ)}
    ∑ c ∈ C_set,
      ∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter
        (inPhiRange (Finset.univ.filter (fun j => lab j = 2)) c), Audit.A2790.probAV n p V ≤
      ((n : ℝ) + 1) ^ D_max * (B_bound * (4 / 3 : ℝ) ^ D_max) ^ n * (2 / (t : ℝ)) ^ (n / 2) := by
  intro Box0 Box1 C_set
  have hM_pos : 0 < M_val := lt_of_lt_of_le zero_lt_one hM_ge1
  have ht_pos : 1 ≤ t := by omega
  set J0 := Finset.univ.filter (fun j : Fin n => lab j = 0)
  set J1 := Finset.univ.filter (fun j : Fin n => lab j = 1)
  set J2 := Finset.univ.filter (fun j : Fin n => lab j = 2)
  have hD_le : r + J2.card ≤ D_max := by omega
  have hphi_each : ∀ c ∈ C_set,
      ∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter (inPhiRange J2 c), Audit.A2790.probAV n p V ≤
        ((n : ℝ) + 1) ^ D_max * M_val ^ D_max / M_val ^ n := by
    intro c _
    have h1 := sum_probAV_fixed_phi_le (n := n) (p := p) (k := k) (r := r) hp3 hn1 hk_le J2 c
    rw [← hM_eq] at h1
    refine le_trans h1 ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hD_le)
      (pow_le_pow_right₀ hM_ge1 hD_le) (by positivity) (by positivity)
  have hBox0_le : (Box0.card : ℝ) ≤ (2 / (t : ℝ)) * (B_bound * M_val) := by
    have h1 := shrunk_box_card_le (fun i => 2 ^ (e i)) ht_pos hex_i0
    exact le_trans h1 (mul_le_mul_of_nonneg_left he_box (by positivity))
  have hBox1_le : (Box1.card : ℝ) ≤ B_bound * M_val := by
    have h1 : (Box1.card : ℝ) = ∏ i : Fin r, (2 * ((2 ^ (e i) : ℕ) : ℝ) + 1) := by
      dsimp only [Box1]
      rw [Fintype.card_piFinset, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Int.card_Icc]
      have : ((2 ^ (e i) : ℕ) : ℤ) + 1 - -((2 ^ (e i) : ℕ) : ℤ) = (2 * 2 ^ (e i) + 1 : ℕ) := by
        push_cast; ring
      rw [this, Int.toNat_natCast]; push_cast; ring
    rw [h1]; exact he_box
  have hJ0_ge : n / 2 ≤ J0.card := by
    have htot : J0.card + J1.card + J2.card = n := by
      have hdisj01 : Disjoint J0 J1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
      have hdisj012 : Disjoint (J0 ∪ J1) J2 := Finset.disjoint_left.mpr fun j hj h2 => by
        rcases Finset.mem_union.mp hj with h0 | h1
        · have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h2).2; omega
        · have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hunion : (J0 ∪ J1) ∪ J2 = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, J0, J1, J2]
        rcases fin3_cases (lab j) with h | h | h <;> simp [h]
      rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj012, hunion,
        Finset.card_univ, Fintype.card_fin]
    omega
  have hC_card_le : (C_set.card : ℝ) ≤ (2 / (t : ℝ)) ^ (n / 2) * (B_bound ^ n * M_val ^ n) := by
    dsimp only [C_set]
    rw [Fintype.card_piFinset, Nat.cast_prod]
    have hterm : ∀ j : Fin n,
        (((if lab j = 0 then Box0 else if lab j = 1 then Box1 else {(0 : Fin r → ℤ)}).card : ℕ) : ℝ) ≤
          (if lab j = 0 then (2 / (t : ℝ)) else 1) * (B_bound * M_val) := by
      intro j
      by_cases h0 : lab j = 0
      · rw [if_pos h0, if_pos h0]; exact hBox0_le
      · by_cases h1 : lab j = 1
        · rw [if_neg h0, if_pos h1, if_neg h0, one_mul]; exact hBox1_le
        · rw [if_neg h0, if_neg h1, if_neg h0, Finset.card_singleton, Nat.cast_one, one_mul]
          nlinarith [hB_ge1, hM_ge1]
    have hprod1 : ∏ j : Fin n,
          (((if lab j = 0 then Box0 else if lab j = 1 then Box1 else {(0 : Fin r → ℤ)}).card : ℕ) : ℝ) ≤
        (∏ j : Fin n, if lab j = 0 then (2 / (t : ℝ)) else 1) * (B_bound * M_val) ^ n := by
      calc _ ≤ ∏ j : Fin n, ((if lab j = 0 then (2 / (t : ℝ)) else 1) * (B_bound * M_val)) :=
            finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hterm j)
        _ = (∏ j : Fin n, if lab j = 0 then (2 / (t : ℝ)) else 1) * (B_bound * M_val) ^ n := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_t : ∏ j : Fin n, (if lab j = 0 then (2 / (t : ℝ)) else 1) = (2 / (t : ℝ)) ^ J0.card := by
      rw [← Finset.prod_filter, Finset.prod_const]
    have h2t_le1 : 2 / (t : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (by omega : 0 < t))]
      exact_mod_cast ht_ge2
    have hpow_t : (2 / (t : ℝ)) ^ J0.card ≤ (2 / (t : ℝ)) ^ (n / 2) :=
      pow_le_pow_of_le_one (by positivity) h2t_le1 hJ0_ge
    rw [hprod_t, mul_pow] at hprod1
    exact le_trans hprod1 (mul_le_mul_of_nonneg_right hpow_t (by positivity))
  calc ∑ c ∈ C_set, ∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter (inPhiRange J2 c), Audit.A2790.probAV n p V
      ≤ ∑ _c ∈ C_set, (((n : ℝ) + 1) ^ D_max * M_val ^ D_max / M_val ^ n) :=
        Finset.sum_le_sum hphi_each
    _ = (C_set.card : ℝ) * (((n : ℝ) + 1) ^ D_max * M_val ^ D_max / M_val ^ n) := by simp
    _ ≤ ((2 / (t : ℝ)) ^ (n / 2) * (B_bound ^ n * M_val ^ n)) *
          (((n : ℝ) + 1) ^ D_max * M_val ^ D_max / M_val ^ n) :=
        mul_le_mul_of_nonneg_right hC_card_le (by positivity)
    _ = ((n : ℝ) + 1) ^ D_max * B_bound ^ n * M_val ^ D_max * (2 / (t : ℝ)) ^ (n / 2) := by
        have hMn_ne : M_val ^ n ≠ 0 := pow_ne_zero n hM_pos.ne'
        have hcancel : M_val ^ n * (((n : ℝ) + 1) ^ D_max * M_val ^ D_max / M_val ^ n) =
            ((n : ℝ) + 1) ^ D_max * M_val ^ D_max := mul_div_cancel₀ _ hMn_ne
        linear_combination (2 / (t : ℝ)) ^ (n / 2) * B_bound ^ n * hcancel
    _ ≤ ((n : ℝ) + 1) ^ D_max * B_bound ^ n * ((4 / 3 : ℝ) ^ D_max) ^ n * (2 / (t : ℝ)) ^ (n / 2) := by
        have hMD : M_val ^ D_max ≤ ((4 / 3 : ℝ) ^ D_max) ^ n := by
          calc M_val ^ D_max ≤ ((4 / 3 : ℝ) ^ n) ^ D_max := pow_le_pow_left₀ hM_pos.le hM_le_43 D_max
            _ = ((4 / 3 : ℝ) ^ D_max) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
        have hnn1 : 0 ≤ ((n : ℝ) + 1) ^ D_max * B_bound ^ n := by positivity
        have hnn2 : 0 ≤ (2 / (t : ℝ)) ^ (n / 2) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMD hnn1) hnn2
    _ = ((n : ℝ) + 1) ^ D_max * (B_bound * (4 / 3 : ℝ) ^ D_max) ^ n * (2 / (t : ℝ)) ^ (n / 2) := by
        rw [mul_pow]; ring

open Classical Pointwise in
lemma regime3b_bound (ε₀ : ℝ) (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 25)
    (ε₁ : ℝ) (hε₁_pos : 0 < ε₁) :
    ∃ (N : ℕ) (P_bd : ℕ → ℝ),
      ∀ (n : ℕ), N ≤ n →
      ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) → P_bd n < (p : ℝ) →
      ∀ (k : ℕ), n ≤ k → k ≤ n * n →
        (3 / 4 + 2 * ε₀) ^ n < (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) →
        ∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter (fun V =>
            Audit.A2790.isExceptional n p (1 / 4 - ε₀ / 100) ε₁ V ∧
            ¬ hasSparseNormal n p V (n / 625)),
          Audit.A2790.probAV n p V ≤ (1 / 8 : ℝ) ^ n := by
  obtain ⟨ε₂_max, hε₂_max_pos, hclaim9⟩ := Audit.A2790.prove_claim_9 ε₀ hε₀_pos hε₀_lt ε₁ hε₁_pos
  set ε₂ : ℝ := min (1 / 2) (ε₂_max / 2)
  have hε₂_pos : 0 < ε₂ := lt_min (by norm_num) (by linarith)
  have hε₂_lt_max : ε₂ < ε₂_max := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hε₂_le_half : ε₂ ≤ 1 / 2 := min_le_left _ _
  have hε₂_le1 : ε₂ ≤ 1 := le_trans hε₂_le_half (by norm_num)
  obtain ⟨C, hC_pos, hA_doub⟩ := hclaim9 ε₂ hε₂_pos hε₂_lt_max
  set K : ℝ := max 1 (C * C)
  have hK1 : 1 ≤ K := le_max_left 1 _
  obtain ⟨d_max, C_F, hC_F_ge1, hfreiman⟩ := freiman_two_proper hK1
  set L : ℝ := 2 * Real.log (1 / ε₂)
  have hL_pos : 0 < L := by
    have hgt1 : (1 : ℝ) < 1 / ε₂ := by
      rw [lt_div_iff₀ hε₂_pos, one_mul]; linarith
    have : 0 < Real.log (1 / ε₂) := Real.log_pos hgt1
    dsimp only [L]; linarith
  set b₂ : ℕ := Nat.floor (10000 * L)
  set D_max : ℕ := d_max + b₂
  set B_bound : ℝ := max 1 ((5 : ℝ) ^ d_max * C_F * C)
  have hB_ge1 : 1 ≤ B_bound := le_max_left 1 _
  set C_exp : ℝ := 3 * B_bound * ((4 / 3 : ℝ) ^ D_max)
  have hC_exp_ge1 : 1 ≤ C_exp := by
    have h43 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ D_max := one_le_pow₀ (by norm_num)
    dsimp only [C_exp]; nlinarith
  set T_req : ℝ := 2 * (16 * C_exp) ^ 3
  have hT_req_ge2 : 2 ≤ T_req := by
    have h16 : (1 : ℝ) ≤ (16 * C_exp) ^ 3 := one_le_pow₀ (by linarith)
    dsimp only [T_req]; linarith
  set C_log : ℕ := Nat.ceil (C_F * C) + 4
  obtain ⟨N_poly, hN_poly⟩ := poly_le_two_pow (d_max + D_max + 1) (C_log + d_max + 2)
  set N_t : ℕ := Nat.ceil ((8000 * Real.sqrt L * T_req) ^ 2) + 1
  set N_0 : ℕ := max (max N_poly N_t) (max (10000 * (b₂ + 1)) (max (4 * D_max + 10) 10))
  let P_bd : ℕ → ℝ := fun n =>
    max (max 3 (2 * (n.factorial : ℝ)))
      (max (100 * K ^ 16 * (C * (2 : ℝ) ^ n) + 100) (4 * C_F * (C * (2 : ℝ) ^ n)))
  refine ⟨N_0, P_bd, ?_⟩
  intro n hn p _ hp_nn hp_bd k hk_ge hk_le hk_low
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp3 : 3 ≤ p := by
    have : (3 : ℝ) < (p : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hp_bd
    exact_mod_cast this.le
  set M_val : ℝ := (2 : ℝ) ^ ((n : ℝ) - (k : ℝ) / (n : ℝ))
  have hM_ge1 : 1 ≤ M_val := by
    refine Real.one_le_rpow (by norm_num) ?_
    rw [sub_nonneg, div_le_iff₀ hn_pos]
    have : (k : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hk_le
    linarith
  have hM_pos : 0 < M_val := lt_of_lt_of_le zero_lt_one hM_ge1
  have hM_le_2n : M_val ≤ (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) n]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) := by positivity
    linarith
  have hM_le_43 : M_val ≤ (4 / 3 : ℝ) ^ n := by
    have hlow34 : (3 / 4 : ℝ) ^ n < (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) :=
      lt_of_le_of_lt (pow_le_pow_left₀ (by norm_num) (by linarith) n) hk_low
    have hinv : M_val = ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)))⁻¹ := by
      dsimp only [M_val]
      rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
    rw [hinv]
    have h1 := inv_anti₀ (by positivity) hlow34.le
    rw [← inv_pow] at h1
    simpa [show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num] using h1
  set ρ₂ : ℝ := 40 * Real.sqrt L / Real.sqrt (n : ℝ)
  have hρ₂_pos : 0 < ρ₂ := by positivity
  set t : ℕ := Nat.floor (1 / (100 * ρ₂))
  have ht_ge_T : T_req ≤ (t : ℝ) := by
    have hsqrt_ge : 8000 * Real.sqrt L * T_req ≤ Real.sqrt (n : ℝ) := by
      have hn_ge : (8000 * Real.sqrt L * T_req) ^ 2 ≤ (n : ℝ) := by
        have h1 : N_t ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
        have h2 : ((Nat.ceil ((8000 * Real.sqrt L * T_req) ^ 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show Nat.ceil _ ≤ n by omega)
        exact le_trans (Nat.le_ceil _) h2
      have hsq : (8000 * Real.sqrt L * T_req) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]; exact hn_ge
      exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    have hval_ge : 2 * T_req ≤ 1 / (100 * ρ₂) := by
      dsimp only [ρ₂]
      rw [le_div_iff₀ (by positivity)]
      have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hrew : 2 * T_req * (100 * (40 * Real.sqrt L / Real.sqrt (n : ℝ))) =
          (8000 * Real.sqrt L * T_req) / Real.sqrt (n : ℝ) := by ring
      rw [hrew, div_le_one hsqrt_n_pos]
      exact hsqrt_ge
    have hfl := Nat.lt_floor_add_one (1 / (100 * ρ₂))
    change 1 / (100 * ρ₂) < (t : ℝ) + 1 at hfl
    linarith
  have ht_ge2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ (t : ℝ) := le_trans hT_req_ge2 ht_ge_T
    exact_mod_cast this
  have ht_pos : 1 ≤ t := by omega
  set E_max : ℕ := n + C_log
  set E_k := (Audit.A2790.combGrassmannian n p k).filter (fun V =>
    Audit.A2790.isExceptional n p (1 / 4 - ε₀ / 100) ε₁ V ∧
    ¬ hasSparseNormal n p V (n / 625))
  -- Define finite index sets for encoding
  let Box0 : ∀ (r : ℕ), (Fin r → ℕ) → Finset (Fin r → ℤ) := fun r e =>
    Fintype.piFinset fun i : Fin r => Finset.Icc (-((2 ^ (e i) / t : ℕ) : ℤ)) ((2 ^ (e i) / t : ℕ) : ℤ)
  let Box1 : ∀ (r : ℕ), (Fin r → ℕ) → Finset (Fin r → ℤ) := fun r e =>
    Fintype.piFinset fun i : Fin r => Finset.Icc (-((2 ^ (e i) : ℕ) : ℤ)) ((2 ^ (e i) : ℕ) : ℤ)
  let E_set : ∀ (r : ℕ), Finset (Fin r → ℕ) := fun r =>
    (Fintype.piFinset fun _ : Fin r => Finset.range (E_max + 1)).filter (fun e =>
      (∃ i₀ : Fin r, t ≤ 2 ^ (e i₀)) ∧
      (∏ i : Fin r, (2 * ((2 ^ (e i) : ℕ) : ℝ) + 1)) ≤ B_bound * M_val)
  let Lab_set : Finset (Fin n → Fin 3) :=
    Finset.univ.filter fun lab =>
      (Finset.univ.filter (fun j : Fin n => lab j = 1)).card ≤ n / 1600 ∧
      (Finset.univ.filter (fun j : Fin n => lab j = 2)).card ≤ b₂
  let C_set : ∀ (r : ℕ), (Fin r → ℕ) → (Fin n → Fin 3) → Finset (Fin n → Fin r → ℤ) := fun r e lab =>
    Fintype.piFinset fun j : Fin n =>
      if lab j = 0 then Box0 r e else if lab j = 1 then Box1 r e else {(0 : Fin r → ℤ)}
  let S_phi_enc : ∀ (r : ℕ), (Fin n → Fin 3) → (Fin n → Fin r → ℤ) →
      Finset (Submodule (ZMod p) (Fin n → ZMod p)) := fun r lab c =>
    (Audit.A2790.combGrassmannian n p k).filter
      (inPhiRange (Finset.univ.filter (fun j => lab j = 2)) c)
  -- Every V ∈ E_k belongs to S_phi_enc r lab c for some valid (r, e, lab, c)
  have hcover_Ek : ∀ V ∈ E_k, ∃ r ∈ Finset.range (d_max + 1), ∃ e ∈ E_set r,
      ∃ lab ∈ Lab_set, ∃ c ∈ C_set r e lab, V ∈ S_phi_enc r lab c := by
    intro V hV
    have ⟨hV_comb, hV_ex, hV_not_sp⟩ := Finset.mem_filter.mp hV
    have hp_fact : 2 * n.factorial < p := by
      have : 2 * (n.factorial : ℝ) < (p : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hp_bd
      exact_mod_cast this
    have ht_le_inv : (t : ℝ) ≤ 1 / (100 * ρ₂) := Nat.floor_le (by positivity)
    have hb2_n : 10000 * (b₂ + 1) ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    refine exceptional_hyperplane_encoding (d_max := d_max) (C_log := C_log)
      (by omega) hb2_n hp_fact hε₂_pos hε₂_le1 hC_pos hC_F_ge1
      hL_pos rfl rfl (le_max_right 1 _) hM_pos hM_le_2n hρ₂_pos rfl ht_pos ht_le_inv
      (by omega) (by omega) rfl hV_comb hV_not_sp ?_
    intro a hV_iff
    set Λ := Audit.A2790.spectrum a ε₂
    set A := Audit.A2790.bohrSet Λ
    obtain ⟨hA_low, hA_le_AA, hAA_high⟩ := hA_doub n (by omega) p hp_nn k hk_ge hk_le V a hV_comb hV_ex hV_iff
    have hA_ne : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [bohrNorm_zero']; norm_num⟩⟩
    have hA_le_CM : (A.card : ℝ) ≤ C * M_val := le_trans hA_le_AA hAA_high
    have hAA_le : ((A + A).card : ℝ) ≤ K * (A.card : ℝ) := by
      have h1 : ((A + A).card : ℝ) ≤ (C * C) * (A.card : ℝ) := by
        have hM_le : M_val ≤ C * (A.card : ℝ) := by
          have := mul_le_mul_of_nonneg_left hA_low hC_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at this
        calc ((A + A).card : ℝ) ≤ C * M_val := hAA_high
          _ ≤ C * (C * (A.card : ℝ)) := mul_le_mul_of_nonneg_left hM_le hC_pos.le
          _ = (C * C) * (A.card : ℝ) := by ring
      exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Nat.cast_nonneg _))
    have hp1 : 100 * K ^ 16 * (A.card : ℝ) + 100 < (p : ℝ) := by
      have hA2 : (A.card : ℝ) ≤ C * (2 : ℝ) ^ n := le_trans hA_le_CM (mul_le_mul_of_nonneg_left hM_le_2n hC_pos.le)
      have h1 : 100 * K ^ 16 * (A.card : ℝ) + 100 ≤ 100 * K ^ 16 * (C * (2 : ℝ) ^ n) + 100 := by
        nlinarith [pow_nonneg (le_trans zero_le_one hK1) 16]
      exact lt_of_le_of_lt h1 (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hp_bd)
    have hp2 : 4 * C_F * (A.card : ℝ) < (p : ℝ) := by
      have hA2 : (A.card : ℝ) ≤ C * (2 : ℝ) ^ n := le_trans hA_le_CM (mul_le_mul_of_nonneg_left hM_le_2n hC_pos.le)
      have h1 : 4 * C_F * (A.card : ℝ) ≤ 4 * C_F * (C * (2 : ℝ) ^ n) := by nlinarith [hC_F_ge1]
      exact lt_of_le_of_lt h1 (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hp_bd)
    exact ⟨hA_le_CM, hfreiman hA_ne hAA_le hp1 hp2⟩
  -- Union bound over (r, e, lab, c)
  have hEk_sub : E_k ⊆ (Finset.range (d_max + 1)).biUnion fun r =>
      (E_set r).biUnion fun e => Lab_set.biUnion fun lab =>
        (C_set r e lab).biUnion fun c => S_phi_enc r lab c := by
    intro V hV
    obtain ⟨r, hr, e, he, lab, hlab, c, hc, hVs⟩ := hcover_Ek V hV
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_biUnion.mpr ⟨e, he,
      Finset.mem_biUnion.mpr ⟨lab, hlab, Finset.mem_biUnion.mpr ⟨c, hc, hVs⟩⟩⟩⟩
  have hprob_nn : ∀ V, 0 ≤ Audit.A2790.probAV n p V := fun V => by
    unfold Audit.A2790.probAV; positivity
  have hsum_union : ∑ V ∈ E_k, Audit.A2790.probAV n p V ≤
      ∑ r ∈ Finset.range (d_max + 1), ∑ e ∈ E_set r, ∑ lab ∈ Lab_set, ∑ c ∈ C_set r e lab,
        ∑ V ∈ S_phi_enc r lab c, Audit.A2790.probAV n p V := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hEk_sub (fun V _ _ => hprob_nn V)
    refine le_trans h1 ?_
    refine le_trans (finset_sum_biUnion_le _ _ _ hprob_nn) ?_
    refine Finset.sum_le_sum fun r _ => ?_
    refine le_trans (finset_sum_biUnion_le _ _ _ hprob_nn) ?_
    refine Finset.sum_le_sum fun e _ => ?_
    refine le_trans (finset_sum_biUnion_le _ _ _ hprob_nn) ?_
    refine Finset.sum_le_sum fun lab _ => ?_
    exact finset_sum_biUnion_le _ _ _ hprob_nn
  -- Bound inner sum for each fixed (r, e, lab) via regime3b_fixed_relab_bound
  have hinner : ∀ r ∈ Finset.range (d_max + 1), ∀ e ∈ E_set r, ∀ lab ∈ Lab_set,
      ∑ c ∈ C_set r e lab, ∑ V ∈ S_phi_enc r lab c, Audit.A2790.probAV n p V ≤
        ((n : ℝ) + 1) ^ D_max * (B_bound * (4 / 3 : ℝ) ^ D_max) ^ n * (2 / (t : ℝ)) ^ (n / 2) := by
    intro r hr e he lab hlab
    have hr_le : r ≤ d_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have ⟨_, hex_i0, he_box⟩ := Finset.mem_filter.mp he
    have ⟨_, hlab1, hlab2⟩ := Finset.mem_filter.mp hlab
    have hb2_n : 10000 * (b₂ + 1) ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    exact regime3b_fixed_relab_bound hp3 (by omega) hk_le hr_le rfl hB_ge1 hM_ge1 hM_le_43 rfl
      ht_ge2 hb2_n e hex_i0 he_box lab hlab1 hlab2
  -- Combine outer sums over r, e, lab
  have hE_card : ∀ r ∈ Finset.range (d_max + 1), ((E_set r).card : ℝ) ≤ ((E_max : ℝ) + 1) ^ d_max := by
    intro r hr
    have hr_le : r ≤ d_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 : (E_set r).card ≤ (E_max + 1) ^ r := by
      have hsub : (E_set r).card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range (E_max + 1)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin] at hsub
      exact hsub
    have h1r : ((E_set r).card : ℝ) ≤ ((E_max : ℝ) + 1) ^ r := by exact_mod_cast h1
    exact le_trans h1r (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) E_max]) hr_le)
  have hLab_card : (Lab_set.card : ℝ) ≤ (3 : ℝ) ^ n := by
    have h1 : Lab_set.card ≤ (Finset.univ : Finset (Fin n → Fin 3)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const] at h1
    exact_mod_cast h1
  have htotal : ∑ V ∈ E_k, Audit.A2790.probAV n p V ≤
      ((d_max : ℝ) + 1) * ((E_max : ℝ) + 1) ^ d_max * ((n : ℝ) + 1) ^ D_max *
        C_exp ^ n * (2 / (t : ℝ)) ^ (n / 2) := by
    refine le_trans hsum_union ?_
    calc ∑ r ∈ Finset.range (d_max + 1), ∑ e ∈ E_set r, ∑ lab ∈ Lab_set, ∑ c ∈ C_set r e lab,
          ∑ V ∈ S_phi_enc r lab c, Audit.A2790.probAV n p V
        ≤ ∑ r ∈ Finset.range (d_max + 1), ∑ _e ∈ E_set r, ∑ _lab ∈ Lab_set,
            (((n : ℝ) + 1) ^ D_max * (B_bound * (4 / 3 : ℝ) ^ D_max) ^ n * (2 / (t : ℝ)) ^ (n / 2)) :=
          Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun e he => Finset.sum_le_sum fun lab hlab =>
            hinner r hr e he lab hlab
      _ = ∑ r ∈ Finset.range (d_max + 1),
            ((E_set r).card : ℝ) * ((Lab_set.card : ℝ) *
              (((n : ℝ) + 1) ^ D_max * (B_bound * (4 / 3 : ℝ) ^ D_max) ^ n * (2 / (t : ℝ)) ^ (n / 2))) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _r ∈ Finset.range (d_max + 1),
            (((E_max : ℝ) + 1) ^ d_max * ((3 : ℝ) ^ n *
              (((n : ℝ) + 1) ^ D_max * (B_bound * (4 / 3 : ℝ) ^ D_max) ^ n * (2 / (t : ℝ)) ^ (n / 2)))) := by
          refine Finset.sum_le_sum fun r hr => ?_
          refine mul_le_mul (hE_card r hr)
            (mul_le_mul_of_nonneg_right hLab_card (by positivity))
            (by positivity) (by positivity)
      _ = ((d_max : ℝ) + 1) * ((E_max : ℝ) + 1) ^ d_max * ((n : ℝ) + 1) ^ D_max *
            C_exp ^ n * (2 / (t : ℝ)) ^ (n / 2) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          dsimp only [C_exp]
          rw [mul_pow, mul_pow, mul_pow]; ring
  -- Final numeric collapse: poly <= 2^n and C_exp^n * (2/t)^(n/2) <= (1/16)^n => <= (1/8)^n
  have hpoly_le : ((d_max : ℝ) + 1) * ((E_max : ℝ) + 1) ^ d_max * ((n : ℝ) + 1) ^ D_max ≤ (2 : ℝ) ^ n := by
    have hbase1 : (d_max : ℝ) + 1 ≤ ((n + (C_log + d_max + 2) : ℕ) : ℝ) := by push_cast; linarith
    have hbase2 : (E_max : ℝ) + 1 ≤ ((n + (C_log + d_max + 2) : ℕ) : ℝ) := by
      dsimp only [E_max]; push_cast; linarith
    have hbase3 : (n : ℝ) + 1 ≤ ((n + (C_log + d_max + 2) : ℕ) : ℝ) := by push_cast; linarith
    have hprod : ((d_max : ℝ) + 1) * ((E_max : ℝ) + 1) ^ d_max * ((n : ℝ) + 1) ^ D_max ≤
        ((n + (C_log + d_max + 2) : ℕ) : ℝ) ^ (d_max + D_max + 1) := by
      have h1 : ((E_max : ℝ) + 1) ^ d_max ≤ ((n + (C_log + d_max + 2) : ℕ) : ℝ) ^ d_max :=
        pow_le_pow_left₀ (by positivity) hbase2 _
      have h2 : ((n : ℝ) + 1) ^ D_max ≤ ((n + (C_log + d_max + 2) : ℕ) : ℝ) ^ D_max :=
        pow_le_pow_left₀ (by positivity) hbase3 _
      calc ((d_max : ℝ) + 1) * ((E_max : ℝ) + 1) ^ d_max * ((n : ℝ) + 1) ^ D_max
          ≤ ((n + (C_log + d_max + 2) : ℕ) : ℝ) *
              ((n + (C_log + d_max + 2) : ℕ) : ℝ) ^ d_max *
              ((n + (C_log + d_max + 2) : ℕ) : ℝ) ^ D_max :=
            mul_le_mul (mul_le_mul hbase1 h1 (by positivity) (by positivity)) h2 (by positivity) (by positivity)
        _ = ((n + (C_log + d_max + 2) : ℕ) : ℝ) ^ (d_max + D_max + 1) := by
            rw [pow_add, pow_add, pow_one]; ring
    exact le_trans hprod (hN_poly n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn))
  have h2t_pow : (2 / (t : ℝ)) ^ (n / 2) ≤ (1 / (16 * C_exp)) ^ n := by
    have h2t_le : 2 / (t : ℝ) ≤ (1 / (16 * C_exp)) ^ 3 := by
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < t))]
      have h1 : 2 = (1 / (16 * C_exp)) ^ 3 * T_req := by
        dsimp only [T_req]; field_simp [(show (16 * C_exp) ≠ 0 by linarith)]
      rw [h1]
      exact mul_le_mul_of_nonneg_left ht_ge_T (by positivity)
    have h3n : n ≤ 3 * (n / 2) := by
      have : 10 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
      omega
    have hle1 : 1 / (16 * C_exp) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    calc (2 / (t : ℝ)) ^ (n / 2)
        ≤ ((1 / (16 * C_exp)) ^ 3) ^ (n / 2) := pow_le_pow_left₀ (by positivity) h2t_le _
      _ = (1 / (16 * C_exp)) ^ (3 * (n / 2)) := (pow_mul _ 3 _).symm
      _ ≤ (1 / (16 * C_exp)) ^ n := pow_le_pow_of_le_one (by positivity) hle1 h3n
  calc ∑ V ∈ E_k, Audit.A2790.probAV n p V
      ≤ ((d_max : ℝ) + 1) * ((E_max : ℝ) + 1) ^ d_max * ((n : ℝ) + 1) ^ D_max *
          C_exp ^ n * (2 / (t : ℝ)) ^ (n / 2) := htotal
    _ ≤ (2 : ℝ) ^ n * C_exp ^ n * (1 / (16 * C_exp)) ^ n :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpoly_le (by positivity)) h2t_pow (by positivity) (by positivity)
    _ = (2 * C_exp * (1 / (16 * C_exp))) ^ n := by rw [← mul_pow, ← mul_pow]
    _ = (1 / 8 : ℝ) ^ n := by
        congr 1; field_simp [(show C_exp ≠ 0 by linarith)]; ring


/- ============================================================
   Part 6: Final Assembly (Proof of Audit.A2790.claim_1)
   ============================================================ -/

lemma quasipoly_le_r_pow {r : ℝ} (hr : 1 < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 + (n : ℝ) * (2 * (n : ℝ)) ^ (Nat.log 2 (2 * n) + 1)) * (5 * (n : ℝ) ^ 2 + 5) ≤ r ^ n := by
  set c : ℕ := Nat.ceil (1 / (r - 1)) + 1
  have hc_pos : 1 ≤ c := Nat.succ_pos _
  have hrc : (2 : ℝ) ≤ r ^ c := by
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) c
    have h1 : 1 + (c : ℝ) * (r - 1) ≤ r ^ c := by simpa [add_sub_cancel] using hbern
    have h2 : 1 / (r - 1) ≤ (c : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
    have h3 : 1 ≤ (c : ℝ) * (r - 1) := (div_le_iff₀ (by linarith)).mp h2
    linarith
  set K₀ : ℕ := max 10 (64 * c + 10)
  refine ⟨2 ^ (K₀ + 2), fun n hn => ?_⟩
  set L := Nat.log 2 (2 * n) + 1
  have h2L : 2 * n < 2 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * n)
  have hn_pos : 1 ≤ n := le_trans (Nat.one_le_pow _ 2 (by decide)) hn
  have hL_ge : K₀ + 4 ≤ L := by
    have h1 : 2 ^ (K₀ + 3) ≤ 2 * n := by
      have : 2 ^ (K₀ + 3) = 2 * 2 ^ (K₀ + 2) := by rw [pow_succ']
      omega
    have h2 := Nat.log_mono_right (b := 2) h1
    rw [Nat.log_pow (by decide : 1 < 2)] at h2
    dsimp only [L]; omega
  set k := L - 2
  have hk_ge : K₀ ≤ k := by omega
  have h2k_le_n : 2 ^ k ≤ n := by
    have hlog : 2 ^ Nat.log 2 (2 * n) ≤ 2 * n := Nat.pow_log_le_self 2 (by omega)
    have hkeq : Nat.log 2 (2 * n) = k + 1 := by omega
    rw [hkeq, pow_succ'] at hlog
    omega
  -- Show LHS <= 2 ^ (L^2 + 4 * L + 6)
  have hlhs_le : (1 + (n : ℝ) * (2 * (n : ℝ)) ^ L) * (5 * (n : ℝ) ^ 2 + 5) ≤
      (2 : ℝ) ^ (L ^ 2 + 4 * L + 6) := by
    have h2n_le : (2 * (n : ℝ)) ≤ (2 : ℝ) ^ L := by exact_mod_cast h2L.le
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ L := by linarith
    have h1 : (2 * (n : ℝ)) ^ L ≤ (2 : ℝ) ^ (L ^ 2) := by
      calc (2 * (n : ℝ)) ^ L ≤ ((2 : ℝ) ^ L) ^ L := pow_le_pow_left₀ (by positivity) h2n_le L
        _ = (2 : ℝ) ^ (L ^ 2) := by rw [← pow_mul, sq]
    have h2 : 1 + (n : ℝ) * (2 * (n : ℝ)) ^ L ≤ (2 : ℝ) ^ (L ^ 2 + L + 1) := by
      have ha : (n : ℝ) * (2 * (n : ℝ)) ^ L ≤ (2 : ℝ) ^ (L ^ 2 + L) := by
        rw [show (2 : ℝ) ^ (L ^ 2 + L) = (2 : ℝ) ^ L * (2 : ℝ) ^ (L ^ 2) by rw [← pow_add, add_comm]]
        exact mul_le_mul hn_le h1 (by positivity) (by positivity)
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (L ^ 2 + L) := one_le_pow₀ (by norm_num)
      rw [show (2 : ℝ) ^ (L ^ 2 + L + 1) = (2 : ℝ) ^ (L ^ 2 + L) * 2 by rw [pow_succ]]; linarith
    have h3 : 5 * (n : ℝ) ^ 2 + 5 ≤ (2 : ℝ) ^ (2 * L + 5) := by
      have hsq : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * L) := by
        calc (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2
          _ = (2 : ℝ) ^ (2 * L) := by rw [← pow_mul, mul_comm]
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * L) := one_le_pow₀ (by norm_num)
      rw [pow_add]
      have h25 : (2 : ℝ) ^ 5 = 32 := by norm_num
      rw [h25]; nlinarith
    calc (1 + (n : ℝ) * (2 * (n : ℝ)) ^ L) * (5 * (n : ℝ) ^ 2 + 5)
        ≤ (2 : ℝ) ^ (L ^ 2 + L + 1) * (2 : ℝ) ^ (2 * L + 5) :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (L ^ 2 + 3 * L + 6) := by rw [← pow_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (L ^ 2 + 4 * L + 6) := pow_le_pow_right₀ (by norm_num) (by omega)
  -- Show c * (L^2 + 4 * L + 6) <= n, so L^2 + 4 * L + 6 <= n / c
  have hexp_le : L ^ 2 + 4 * L + 6 ≤ n / c := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    have hLk : L ≤ 2 * k := by omega
    have hquad : (L ^ 2 + 4 * L + 6) * c ≤ 64 * c * k ^ 2 := by
      have hk1 : 1 ≤ k := by omega
      have hLsq : L ^ 2 ≤ 4 * k ^ 2 := by nlinarith
      have h4L : 4 * L ≤ 8 * k ^ 2 := by nlinarith
      have h6 : 6 ≤ 6 * k ^ 2 := by nlinarith
      nlinarith
    have hcube : 64 * c * k ^ 2 ≤ k ^ 3 := by
      have hck : 64 * c ≤ k := le_trans (by dsimp only [K₀]; omega) hk_ge
      nlinarith
    exact le_trans hquad (le_trans hcube (le_trans (cube_le_two_pow k (by omega)) h2k_le_n))
  calc (1 + (n : ℝ) * (2 * (n : ℝ)) ^ L) * (5 * (n : ℝ) ^ 2 + 5)
      ≤ (2 : ℝ) ^ (L ^ 2 + 4 * L + 6) := hlhs_le
    _ ≤ (2 : ℝ) ^ (n / c) := pow_le_pow_right₀ (by norm_num) hexp_le
    _ ≤ (r ^ c) ^ (n / c) := pow_le_pow_left₀ (by norm_num) hrc _
    _ = r ^ (c * (n / c)) := (pow_mul r c _).symm
    _ ≤ r ^ n := pow_le_pow_right₀ hr.le (by rw [mul_comm]; exact Nat.div_mul_le_self n c)

lemma sparse_term_le_three_quarters (n : ℕ) :
    (n : ℝ) * (2 : ℝ) ^ (((n / 625 : ℕ) : ℤ) - (n : ℤ)) *
      ((1 + 1 / 100 : ℝ) ^ n / (1 / 100 : ℝ) ^ (n / 625)) ≤
      (n : ℝ) * (3 / 4 : ℝ) ^ n := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  have hz : (2 : ℝ) ^ (((n / 625 : ℕ) : ℤ) - (n : ℤ)) = (2 : ℝ) ^ (n / 625) / (2 : ℝ) ^ n := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  rw [hz]
  have hrew : ((2 : ℝ) ^ (n / 625) / (2 : ℝ) ^ n) * ((1 + 1 / 100 : ℝ) ^ n / (1 / 100 : ℝ) ^ (n / 625)) =
      (101 / 200 : ℝ) ^ n * (200 : ℝ) ^ (n / 625) := by
    have h1 : (2 : ℝ) ^ (n / 625) / (1 / 100 : ℝ) ^ (n / 625) = (200 : ℝ) ^ (n / 625) := by
      rw [← div_pow]; congr 1; norm_num
    have h2 : (1 + 1 / 100 : ℝ) ^ n / (2 : ℝ) ^ n = (101 / 200 : ℝ) ^ n := by
      rw [← div_pow]; congr 1; norm_num
    calc ((2 : ℝ) ^ (n / 625) / (2 : ℝ) ^ n) * ((1 + 1 / 100 : ℝ) ^ n / (1 / 100 : ℝ) ^ (n / 625))
        = ((1 + 1 / 100 : ℝ) ^ n / (2 : ℝ) ^ n) * ((2 : ℝ) ^ (n / 625) / (1 / 100 : ℝ) ^ (n / 625)) := by ring
      _ = (101 / 200 : ℝ) ^ n * (200 : ℝ) ^ (n / 625) := by rw [h1, h2]
  rw [hrew]
  have h200 : (200 : ℝ) ≤ (14 / 10 : ℝ) ^ 20 := by norm_num
  have hpow200 : (200 : ℝ) ^ (n / 625) ≤ (14 / 10 : ℝ) ^ n := by
    calc (200 : ℝ) ^ (n / 625)
        ≤ ((14 / 10 : ℝ) ^ 20) ^ (n / 625) := pow_le_pow_left₀ (by norm_num) h200 _
      _ = (14 / 10 : ℝ) ^ (20 * (n / 625)) := (pow_mul _ 20 _).symm
      _ ≤ (14 / 10 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  calc (101 / 200 : ℝ) ^ n * (200 : ℝ) ^ (n / 625)
      ≤ (101 / 200 : ℝ) ^ n * (14 / 10 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hpow200 (by positivity)
    _ = (101 / 200 * (14 / 10) : ℝ) ^ n := (mul_pow _ _ n).symm
    _ ≤ (3 / 4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n

theorem solution : Audit.A2790.claim_1 := by
  classical
  intro ε hε
  set ε₀ : ℝ := min (ε / 4) (1 / 100)
  have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (by norm_num)
  have hε₀_lt25 : ε₀ < 25 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set α : ℝ := 3 / 4 + 2 * ε₀
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt1 : α < 1 := by
    have : ε₀ ≤ 1 / 100 := min_le_right _ _
    dsimp only [α]; linarith
  have hα_lt : α < 3 / 4 + ε := by
    have : ε₀ ≤ ε / 4 := min_le_left _ _
    dsimp only [α]; linarith
  set m₁ : ℕ := Nat.ceil (100 / ε₀) + 1
  set ε₁ : ℝ := (1 / 16 : ℝ) ^ m₁
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨N_unex, h_unex⟩ := Audit.A2790.prove_claim_3 ε₀ hε₀_pos hε₀_lt25 ε₁ hε₁_pos (1 / 2) (by norm_num)
  obtain ⟨N_ex, P_bd, h_ex⟩ := regime3b_bound ε₀ hε₀_pos hε₀_lt25 ε₁ hε₁_pos
  have hr_gt1 : 1 < (3 / 4 + ε) / α := (one_lt_div hα_pos).mpr hα_lt
  obtain ⟨N_qp, h_qp⟩ := quasipoly_le_r_pow hr_gt1
  refine ⟨max (max N_unex N_ex) (max N_qp 4), fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_unex : N_unex ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_ex : N_ex ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_qp : N_qp ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  -- Choose a prime p larger than all required thresholds
  set P_req : ℕ := Nat.ceil (max (max ((n : ℝ) ^ ((n : ℝ) / 2)) (P_bd n)) (2 * (n.factorial : ℝ) + 4)) + 1
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes P_req
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hp_gt_req : max (max ((n : ℝ) ^ ((n : ℝ) / 2)) (P_bd n)) (2 * (n.factorial : ℝ) + 4) < (p : ℝ) := by
    have h1 : (P_req : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
    have h2 : max (max ((n : ℝ) ^ ((n : ℝ) / 2)) (P_bd n)) (2 * (n.factorial : ℝ) + 4) ≤
        (Nat.ceil (max (max ((n : ℝ) ^ ((n : ℝ) / 2)) (P_bd n)) (2 * (n.factorial : ℝ) + 4)) : ℝ) := Nat.le_ceil _
    dsimp only [P_req] at h1; push_cast at h1; linarith
  have hp_nn : (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hp_gt_req
  have hp_Pbd : P_bd n < (p : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hp_gt_req
  have hp_fact : 2 * n.factorial < p := by
    have : 2 * (n.factorial : ℝ) < (p : ℝ) := by
      have := lt_of_le_of_lt (le_max_right _ _) hp_gt_req; linarith
    exact_mod_cast this
  have hp3 : 3 ≤ p := by
    have : (3 : ℝ) < (p : ℝ) := by
      have := lt_of_le_of_lt (le_max_right _ _) hp_gt_req
      linarith [Nat.cast_nonneg (α := ℝ) n.factorial]
    exact_mod_cast this.le
  -- Split Finset.Icc n (n * n) into K1 (small), K2 (large), K3 (middle)
  let K_all := Finset.Icc n (n * n)
  let K1 := K_all.filter (fun k : ℕ => (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) ≤ α ^ n)
  let K2 := K_all.filter (fun k : ℕ => 100 / Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)))
  let K3 := K_all.filter (fun k : ℕ =>
    α ^ n < (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) ∧
    (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) < 100 / Real.sqrt (n : ℝ))
  have hprob_nn : ∀ k : ℕ, 0 ≤ ∑ V ∈ Audit.A2790.combGrassmannian n p k, Audit.A2790.probAV n p V :=
    fun k => Finset.sum_nonneg fun V _ => by unfold Audit.A2790.probAV; positivity
  have hK_cover : K_all ⊆ (K1 ∪ K2) ∪ K3 := by
    intro k hk
    by_cases h1 : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) ≤ α ^ n
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, h1⟩))
    · by_cases h2 : 100 / Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, not_le.mp h1, not_le.mp h2⟩)
  have hsum_split :
      ∑ k ∈ K_all, ∑ V ∈ Audit.A2790.combGrassmannian n p k, Audit.A2790.probAV n p V ≤
      (∑ k ∈ K1, ∑ V ∈ Audit.A2790.combGrassmannian n p k, Audit.A2790.probAV n p V) +
      (∑ k ∈ K2, ∑ V ∈ Audit.A2790.combGrassmannian n p k, Audit.A2790.probAV n p V) +
      (∑ k ∈ K3, ∑ V ∈ Audit.A2790.combGrassmannian n p k, Audit.A2790.probAV n p V) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hK_cover (fun k _ _ => hprob_nn k)
    have h2 := finset_sum_union_le (K1 ∪ K2) K3
      (fun k => ∑ V ∈ Audit.A2790.combGrassmannian n p k, Audit.A2790.probAV n p V) hprob_nn
    have h3 := finset_sum_union_le K1 K2
      (fun k => ∑ V ∈ Audit.A2790.combGrassmannian n p k, Audit.A2790.probAV n p V) hprob_nn
    linarith
  -- Bound K1 via Audit.A2790.prove_claim_2
  have hK1_le : ∑ k ∈ K1, ∑ V ∈ Audit.A2790.combGrassmannian n p k, Audit.A2790.probAV n p V ≤
      (n : ℝ) * α ^ n :=
    Audit.A2790.prove_claim_2 n (by omega) p hp_nn α hα_pos hα_lt1
  -- Bound K2 via regime2_bound + sparse_term_le_three_quarters
  have hK2_le : ∑ k ∈ K2, ∑ V ∈ Audit.A2790.combGrassmannian n p k, Audit.A2790.probAV n p V ≤
      (n : ℝ) * α ^ n := by
    have h1 := le_trans (regime2_bound hn4 hp_fact) (sparse_term_le_three_quarters n)
    have h34_le : (3 / 4 : ℝ) ^ n ≤ α ^ n := pow_le_pow_left₀ (by norm_num) (by dsimp only [α]; linarith) n
    exact le_trans h1 (mul_le_mul_of_nonneg_left h34_le (Nat.cast_nonneg n))
  -- Split K3 into unexceptional, exceptional+sparse, and exceptional+non-sparse
  have hK3_le : ∑ k ∈ K3, ∑ V ∈ Audit.A2790.combGrassmannian n p k, Audit.A2790.probAV n p V ≤
      ((n : ℝ) ^ 2 * (1 / 4 : ℝ) ^ n) + ((n : ℝ) * α ^ n) + ((n : ℝ) ^ 2 * (1 / 8 : ℝ) ^ n) := by
    have hsplit_V : ∀ k ∈ K3,
        ∑ V ∈ Audit.A2790.combGrassmannian n p k, Audit.A2790.probAV n p V ≤
          (∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter
            (Audit.A2790.isUnexceptional n p (1 / 4 - ε₀ / 100) ε₁), Audit.A2790.probAV n p V) +
          (∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter
            (fun V => hasSparseNormal n p V (n / 625)), Audit.A2790.probAV n p V) +
          (∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter
            (fun V => Audit.A2790.isExceptional n p (1 / 4 - ε₀ / 100) ε₁ V ∧
              ¬ hasSparseNormal n p V (n / 625)), Audit.A2790.probAV n p V) := by
      intro k _
      set G := Audit.A2790.combGrassmannian n p k
      let G1 := G.filter (Audit.A2790.isUnexceptional n p (1 / 4 - ε₀ / 100) ε₁)
      let G2 := G.filter (fun V => hasSparseNormal n p V (n / 625))
      let G3 := G.filter (fun V => Audit.A2790.isExceptional n p (1 / 4 - ε₀ / 100) ε₁ V ∧
        ¬ hasSparseNormal n p V (n / 625))
      have hsub : G ⊆ (G1 ∪ G2) ∪ G3 := by
        intro V hV
        by_cases hu : Audit.A2790.isUnexceptional n p (1 / 4 - ε₀ / 100) ε₁ V
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hV, hu⟩))
        · have hex : Audit.A2790.isExceptional n p (1 / 4 - ε₀ / 100) ε₁ V := by
            unfold Audit.A2790.isUnexceptional at hu
            unfold Audit.A2790.isExceptional; linarith
          by_cases hsp : hasSparseNormal n p V (n / 625)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hV, hsp⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hV, hex, hsp⟩)
      have hnn : ∀ V, 0 ≤ Audit.A2790.probAV n p V := fun V => by unfold Audit.A2790.probAV; positivity
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun V _ _ => hnn V)
      have h2 := finset_sum_union_le (G1 ∪ G2) G3 (Audit.A2790.probAV n p) hnn
      have h3 := finset_sum_union_le G1 G2 (Audit.A2790.probAV n p) hnn
      linarith
    have hsum3 := Finset.sum_le_sum hsplit_V
    simp only [Finset.sum_add_distrib] at hsum3
    have hK3_card : (K3.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : K3.card ≤ K_all.card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : K_all.card ≤ n * n := by
        dsimp only [K_all]; rw [Nat.card_Icc]; omega
      have h3 : (K3.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast le_trans h1 h2
      simpa [sq] using h3
    -- Part A: unexceptional via prove_claim_3
    have hPartA : ∑ k ∈ K3, ∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter
        (Audit.A2790.isUnexceptional n p (1 / 4 - ε₀ / 100) ε₁), Audit.A2790.probAV n p V ≤
        (n : ℝ) ^ 2 * (1 / 4 : ℝ) ^ n := by
      have heach : ∀ k ∈ K3, ∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter
          (Audit.A2790.isUnexceptional n p (1 / 4 - ε₀ / 100) ε₁), Audit.A2790.probAV n p V ≤
          (1 / 4 : ℝ) ^ n := by
        intro k hk
        have ⟨hk_all, hk_low, hk_high⟩ := Finset.mem_filter.mp hk
        have ⟨hk_ge, hk_le⟩ := Finset.mem_Icc.mp hk_all
        have hc3 := h_unex n hn_unex p hp_nn k hk_ge hk_le hk_low hk_high
        have h2half : (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) ≤ (2 : ℝ) ^ n := by
          rw [← Real.rpow_natCast (2 : ℝ) n]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hε₁_pow : ε₁ ^ (ε₀ * (n : ℝ) / 100) ≤ (1 / 16 : ℝ) ^ n := by
          dsimp only [ε₁]
          rw [← Real.rpow_natCast (1 / 16 : ℝ) m₁, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (1 / 16 : ℝ) n]
          refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
          have hm₁_ge : 100 / ε₀ ≤ (m₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
          have hmul : 1 ≤ (m₁ : ℝ) * (ε₀ / 100) := by
            have := mul_le_mul_of_nonneg_right hm₁_ge (show (0 : ℝ) ≤ ε₀ / 100 by positivity)
            have h1 : 100 / ε₀ * (ε₀ / 100) = 1 := by field_simp [hε₀_pos.ne']
            linarith
          calc (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
            _ ≤ ((m₁ : ℝ) * (ε₀ / 100)) * (n : ℝ) := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg n)
            _ = (m₁ : ℝ) * (ε₀ * (n : ℝ) / 100) := by ring
        calc _ ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ n * ε₁ ^ (ε₀ * (n : ℝ) / 100) := hc3
          _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n * (1 / 16 : ℝ) ^ n :=
              mul_le_mul (mul_le_mul_of_nonneg_right h2half (by positivity)) hε₁_pow (by positivity) (by positivity)
          _ = (2 * 2 * (1 / 16) : ℝ) ^ n := by rw [← mul_pow, ← mul_pow]
          _ = (1 / 4 : ℝ) ^ n := by norm_num
      calc _ ≤ ∑ _k ∈ K3, (1 / 4 : ℝ) ^ n := Finset.sum_le_sum heach
        _ = (K3.card : ℝ) * (1 / 4 : ℝ) ^ n := by simp
        _ ≤ (n : ℝ) ^ 2 * (1 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_right hK3_card (by positivity)
    -- Part B: sparse normals across K3 <= sparse_hyperplanes_bound <= n * α^n
    have hPartB : ∑ k ∈ K3, ∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter
        (fun V => hasSparseNormal n p V (n / 625)), Audit.A2790.probAV n p V ≤ (n : ℝ) * α ^ n := by
      have hsub : K3 ⊆ K_all := Finset.filter_subset _ _
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun k => ∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter
          (fun V => hasSparseNormal n p V (n / 625)), Audit.A2790.probAV n p V) hsub fun k _ _ =>
        Finset.sum_nonneg fun V _ => by unfold Audit.A2790.probAV; positivity
      have hn1 : 1 ≤ n := by omega
      have h2 := le_trans h1 (le_trans (sparse_hyperplanes_bound hn1 hp3) (sparse_term_le_three_quarters n))
      have h34_le : (3 / 4 : ℝ) ^ n ≤ α ^ n := pow_le_pow_left₀ (by norm_num) (by dsimp only [α]; linarith) n
      exact le_trans h2 (mul_le_mul_of_nonneg_left h34_le (Nat.cast_nonneg n))
    -- Part C: exceptional non-sparse via regime3b_bound
    have hPartC : ∑ k ∈ K3, ∑ V ∈ (Audit.A2790.combGrassmannian n p k).filter
        (fun V => Audit.A2790.isExceptional n p (1 / 4 - ε₀ / 100) ε₁ V ∧
          ¬ hasSparseNormal n p V (n / 625)), Audit.A2790.probAV n p V ≤
        (n : ℝ) ^ 2 * (1 / 8 : ℝ) ^ n := by
      have heach : ∀ k ∈ K3, _ ≤ (1 / 8 : ℝ) ^ n := fun k hk => by
        have ⟨hk_all, hk_low, _⟩ := Finset.mem_filter.mp hk
        have ⟨hk_ge, hk_le⟩ := Finset.mem_Icc.mp hk_all
        exact h_ex n hn_ex p hp_nn hp_Pbd k hk_ge hk_le hk_low
      calc _ ≤ ∑ _k ∈ K3, (1 / 8 : ℝ) ^ n := Finset.sum_le_sum heach
        _ = (K3.card : ℝ) * (1 / 8 : ℝ) ^ n := by simp
        _ ≤ (n : ℝ) ^ 2 * (1 / 8 : ℝ) ^ n := mul_le_mul_of_nonneg_right hK3_card (by positivity)
    linarith
  -- Combine all regimes
  have hsum_all : ∑ k ∈ K_all, ∑ V ∈ Audit.A2790.combGrassmannian n p k, Audit.A2790.probAV n p V ≤
      (5 * (n : ℝ) ^ 2 + 5) * α ^ n := by
    have h14 : (1 / 4 : ℝ) ^ n ≤ α ^ n := pow_le_pow_left₀ (by norm_num) (by dsimp only [α]; linarith) n
    have h18 : (1 / 8 : ℝ) ^ n ≤ α ^ n := pow_le_pow_left₀ (by norm_num) (by dsimp only [α]; linarith) n
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    have h14' : (n : ℝ) ^ 2 * (1 / 4 : ℝ) ^ n ≤ (n : ℝ) ^ 2 * α ^ n :=
      mul_le_mul_of_nonneg_left h14 (sq_nonneg (n : ℝ))
    have h18' : (n : ℝ) ^ 2 * (1 / 8 : ℝ) ^ n ≤ (n : ℝ) ^ 2 * α ^ n :=
      mul_le_mul_of_nonneg_left h18 (sq_nonneg (n : ℝ))
    have hn_α : (n : ℝ) * α ^ n ≤ (n : ℝ) ^ 2 * α ^ n :=
      mul_le_mul_of_nonneg_right hn_le_sq (by positivity)
    have h5α : 0 ≤ 5 * α ^ n := by positivity
    linarith [hsum_split, hK1_le, hK2_le, hK3_le, h14', h18', hn_α, h5α]
  have hsing := singularityProb_le_hyperplanes (n := n) (p := p) (by omega) hp3
  have hqp_n := h_qp n hn_qp
  rw [div_pow] at hqp_n
  calc Audit.A2790.singularityProb n
      ≤ (1 + (n : ℝ) * (2 * (n : ℝ)) ^ (Nat.log 2 (2 * n) + 1)) *
          ((5 * (n : ℝ) ^ 2 + 5) * α ^ n) :=
        le_trans hsing (mul_le_mul_of_nonneg_left hsum_all (by positivity))
    _ = ((1 + (n : ℝ) * (2 * (n : ℝ)) ^ (Nat.log 2 (2 * n) + 1)) * (5 * (n : ℝ) ^ 2 + 5)) * α ^ n := by ring
    _ ≤ ((3 / 4 + ε) ^ n / α ^ n) * α ^ n := mul_le_mul_of_nonneg_right hqp_n (by positivity)
    _ = (3 / 4 + ε) ^ n := div_mul_cancel₀ _ (by positivity)

end Sub.S6470
