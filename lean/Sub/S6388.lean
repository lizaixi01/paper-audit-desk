import Audit.A4248
import Audit.A4248s68

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6388

open scoped Classical

private lemma mem_completePartite_iff (r m : ℕ) (e : Finset (Fin r × Fin m)) :
    e ∈ (Finset.univ : Finset (Fin r → Fin m)).image
        (fun f => (Finset.univ : Finset (Fin r)).image (fun i => (i, f i))) ↔
      e.card = r ∧ e.image Prod.fst = Finset.univ := by
  constructor
  · rintro he
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
    constructor
    · rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_univ,
        Fintype.card_fin]
    · ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨(i, f i), ⟨i, rfl⟩, rfl⟩
  · rintro ⟨hcard, himg⟩
    have hinj : Set.InjOn Prod.fst (e : Set (Fin r × Fin m)) := by
      rw [← Finset.card_image_iff, himg, Finset.card_univ, Fintype.card_fin, hcard]
    have hex : ∀ i : Fin r, ∃ j : Fin m, (i, j) ∈ e := by
      intro i
      have hi : i ∈ e.image Prod.fst := himg.symm ▸ Finset.mem_univ i
      obtain ⟨⟨i', j⟩, hv, hEq⟩ := Finset.mem_image.mp hi
      dsimp only at hEq
      subst hEq
      exact ⟨j, hv⟩
    let f : Fin r → Fin m := fun i => Classical.choose (hex i)
    have hf : ∀ i : Fin r, (i, f i) ∈ e := fun i => Classical.choose_spec (hex i)
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
    ext ⟨i, j⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i', hEq⟩
      cases hEq
      exact hf i
    · intro hv
      refine ⟨i, ?_⟩
      have hsame : (i, f i) = (i, j) := hinj (hf i) hv rfl
      exact hsame

private lemma krm_listChromaticLe (r m : ℕ) (hr : 2 ≤ r) (hm : 1 ≤ m)
    (E : Finset (Finset (Fin r × Fin m))) (hE : Audit.A4248s68.IsKrmSubgraph r m E) :
    Audit.A4248s68.ListChromaticLe E (2 + Real.log (m : ℝ) / Real.log (r : ℝ)) := by
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r by omega)
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos hr1
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  let ℓ : ℕ := Nat.floor (1 + Real.log (m : ℝ) / Real.log (r : ℝ)) + 1
  have hℓ_le : (ℓ : ℝ) ≤ 2 + Real.log (m : ℝ) / Real.log (r : ℝ) := by
    dsimp [ℓ]
    rw [Nat.cast_add, Nat.cast_one]
    have hfl : (Nat.floor (1 + Real.log (m : ℝ) / Real.log (r : ℝ)) : ℝ) ≤
        1 + Real.log (m : ℝ) / Real.log (r : ℝ) := Nat.floor_le (by positivity)
    linarith
  have hℓ_gt : 1 + Real.log (m : ℝ) / Real.log (r : ℝ) < (ℓ : ℝ) := by
    dsimp [ℓ]
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hrm_lt : r * m < r ^ ℓ := by
    have h1 : Real.log (r : ℝ) + Real.log (m : ℝ) < (ℓ : ℝ) * Real.log (r : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hℓ_gt hlogr
      rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hlogr)] at hmul
      exact hmul
    have h2 : Real.log ((r * m : ℕ) : ℝ) < Real.log ((r ^ ℓ : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (ne_of_gt hrpos) (ne_of_gt hmpos), Nat.cast_pow, Real.log_pow]
      exact h1
    have h3 : ((r * m : ℕ) : ℝ) < ((r ^ ℓ : ℕ) : ℝ) :=
      (Real.log_lt_log_iff (by positivity) (by positivity)).mp h2
    exact Nat.cast_lt.mp h3
  refine ⟨ℓ, hℓ_le, fun L hL => ?_⟩
  let P : Finset ℕ := Finset.univ.biUnion L
  have hLP : ∀ v : Fin r × Fin m, L v ⊆ P := fun v =>
    Finset.subset_biUnion_of_mem L (Finset.mem_univ v)
  let bad (v : Fin r × Fin m) : Finset (P → Fin r) :=
    Finset.univ.filter (fun φ => ∀ c : P, c.1 ∈ L v → φ c = v.1)
  have hbad_card : ∀ v : Fin r × Fin m, (bad v).card = r ^ (P.card - ℓ) := by
    intro v
    have hsub : L v ⊆ P := hLP v
    have hcard_rest : Fintype.card {c : P // c.1 ∉ L v} = P.card - ℓ := by
      have heq : Fintype.card {c : P // c.1 ∉ L v} = Fintype.card {x : ℕ // x ∈ P \ L v} := by
        refine Fintype.card_of_bijective
          (f := fun c : {c : P // c.1 ∉ L v} =>
            (⟨c.1.1, Finset.mem_sdiff.mpr ⟨c.1.2, c.2⟩⟩ : {x : ℕ // x ∈ P \ L v}))
          ⟨?_, ?_⟩
        · intro a b hab
          exact Subtype.ext (Subtype.ext (Subtype.mk.inj hab))
        · intro ⟨x, hx⟩
          obtain ⟨hxP, hxL⟩ := Finset.mem_sdiff.mp hx
          exact ⟨⟨⟨x, hxP⟩, hxL⟩, rfl⟩
      rw [heq, Fintype.card_coe, Finset.card_sdiff_of_subset hsub, hL v]
    have hbij : (bad v).card = (Finset.univ : Finset ({c : P // c.1 ∉ L v} → Fin r)).card := by
      refine Finset.card_bij (fun φ _ c => φ c.1) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro φ₁ hφ₁ φ₂ hφ₂ hEq
        have h₁ := (Finset.mem_filter.mp hφ₁).2
        have h₂ := (Finset.mem_filter.mp hφ₂).2
        funext c
        by_cases hc : c.1 ∈ L v
        · exact (h₁ c hc).trans (h₂ c hc).symm
        · exact congrFun hEq ⟨c, hc⟩
      · intro ψ _
        refine ⟨fun c => if hc : c.1 ∈ L v then v.1 else ψ ⟨c, hc⟩, ?_, ?_⟩
        · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
          intro c hc
          rw [dite_eq_left hc]
        · funext ⟨c, hc⟩
          simp only [dite_eq_right hc]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard_rest]
  have hℓ_le_P : ℓ ≤ P.card := by
    have hv0 : Fin r × Fin m := (⟨0, by omega⟩, ⟨0, by omega⟩)
    rw [← hL hv0]
    exact Finset.card_le_card (hLP hv0)
  have hunion_lt : (Finset.univ.biUnion bad).card < (Finset.univ : Finset (P → Fin r)).card := by
    calc (Finset.univ.biUnion bad).card
        ≤ ∑ v : Fin r × Fin m, (bad v).card := Finset.card_biUnion_le
      _ = ∑ _v : Fin r × Fin m, r ^ (P.card - ℓ) := Finset.sum_congr rfl (fun v _ => hbad_card v)
      _ = (r * m) * r ^ (P.card - ℓ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, smul_eq_mul]
      _ < r ^ ℓ * r ^ (P.card - ℓ) := Nat.mul_lt_mul_of_pos_right hrm_lt (by positivity)
      _ = r ^ P.card := by rw [← pow_add, Nat.add_sub_of_le hℓ_le_P]
      _ = (Finset.univ : Finset (P → Fin r)).card := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  obtain ⟨φ, _, hφ⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
  have hgood : ∀ v : Fin r × Fin m, ∃ c : P, c.1 ∈ L v ∧ φ c ≠ v.1 := by
    intro v
    have hnot : φ ∉ bad v := fun hmem =>
      hφ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hmem⟩)
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
    obtain ⟨c, hcL, hcne⟩ := hnot
    exact ⟨c, hcL, hcne⟩
  let f : Fin r × Fin m → ℕ := fun v => (Classical.choose (hgood v)).1
  have hfL : ∀ v : Fin r × Fin m, f v ∈ L v := fun v => (Classical.choose_spec (hgood v)).1
  have hfφ : ∀ v : Fin r × Fin m, φ (Classical.choose (hgood v)) ≠ v.1 :=
    fun v => (Classical.choose_spec (hgood v)).2
  refine ⟨f, hfL, fun e he hmono => ?_⟩
  obtain ⟨c, hc⟩ := hmono
  have himg := (hE e he).2
  have h0mem : (⟨0, by omega⟩ : Fin r) ∈ e.image Prod.fst := himg.symm ▸ Finset.mem_univ _
  obtain ⟨v₀, hv₀, _⟩ := Finset.mem_image.mp h0mem
  have hcP : c ∈ P := hLP v₀ (hc v₀ hv₀ ▸ hfL v₀)
  let cP : P := ⟨c, hcP⟩
  have hφmem : φ cP ∈ e.image Prod.fst := himg.symm ▸ Finset.mem_univ _
  obtain ⟨v, hv, hv1⟩ := Finset.mem_image.mp hφmem
  have hEq : Classical.choose (hgood v) = cP := Subtype.ext (hc v hv)
  exact hfφ v (by rw [hEq, hv1])

theorem solution : Audit.A4248.claim_68 ↔ Audit.A4248s68.claim_1 := by
  constructor
  · intro h r m hr hm
    have hrm := h r m hr hm
    change ∃ F : Finset (Finset (Fin r × Fin m)),
      F ⊆ (Finset.univ : Finset (Fin r → Fin m)).image
          (fun f => (Finset.univ : Finset (Fin r)).image (fun i => (i, f i))) ∧
        (∀ e ∈ F, ∀ g ∈ F, e ≠ g → (e ∩ g).card ≤ 1) ∧
        (∀ w : Fin r × Fin m, (F.filter (fun e => w ∈ e)).card = m) at hrm
    obtain ⟨F, hsub, hlin, hreg⟩ := hrm
    have hKrm : Audit.A4248s68.IsKrmSubgraph r m F :=
      fun e he => (mem_completePartite_iff r m e).mp (hsub he)
    exact ⟨F, hKrm, hlin, hreg, krm_listChromaticLe r m hr hm F hKrm⟩
  · intro h r m hr hm
    change ∃ F : Finset (Finset (Fin r × Fin m)),
      F ⊆ (Finset.univ : Finset (Fin r → Fin m)).image
          (fun f => (Finset.univ : Finset (Fin r)).image (fun i => (i, f i))) ∧
        (∀ e ∈ F, ∀ g ∈ F, e ≠ g → (e ∩ g).card ≤ 1) ∧
        (∀ w : Fin r × Fin m, (F.filter (fun e => w ∈ e)).card = m)
    obtain ⟨F, hKrm, hlin, hreg, _⟩ := h r m hr hm
    exact ⟨F, fun e he => (mem_completePartite_iff r m e).mpr (hKrm e he), hlin, hreg⟩

end Sub.S6388
