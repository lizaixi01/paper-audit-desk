import Audit.A9034
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10945

open Audit.A9034 Module Submodule
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def shadow (u : E) (hu : u ≠ 0) (v : E) : (ℝ ∙ u)ᗮ :=
  ⟨v - (⟪u,v⟫ / ⟪u,u⟫) • u, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right,
      div_mul_cancel₀ _ (real_inner_self_pos.mpr hu).ne', sub_self]⟩

private theorem shadow_le {u : E} (hu : u ≠ 0) {v w : E}
    (hv : ⟪u,v⟫ ≤ 0) (hw : ⟪u,w⟫ ≤ 0) :
    ⟪shadow u hu v, shadow u hu w⟫ ≤ ⟪v,w⟫ := by
  rw [Submodule.coe_inner]
  have hz : ⟪(shadow u hu v : E),u⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (shadow u hu v).property
  change ⟪(shadow u hu v : E), w - (⟪u,w⟫ / ⟪u,u⟫) • u⟫ ≤ _
  rw [inner_sub_right, real_inner_smul_right, hz, mul_zero, sub_zero]
  change ⟪v - (⟪u,v⟫ / ⟪u,u⟫) • u, w⟫ ≤ _
  rw [inner_sub_left, real_inner_smul_left]
  exact sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg hv (real_inner_self_pos.mpr hu).le) hw)

private theorem negative_ray {u : E} (hu : u ≠ 0) {v : E} (hv : v ≠ 0)
    (h : ⟪u,v⟫ ≤ 0) (hz : shadow u hu v = 0) :
    ∃ c : ℝ, c < 0 ∧ v = c • u := by
  let c := ⟪u,v⟫ / ⟪u,u⟫
  have he : v = c • u := sub_eq_zero.mp (congrArg Subtype.val hz)
  have hc : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (real_inner_self_pos.mpr hu).le
  refine ⟨c,hc.lt_of_ne ?_,he⟩
  intro h0
  rw [h0, zero_smul] at he
  exact hv he

variable [FiniteDimensional ℝ E]

private theorem dim_drop {u : E} (hu : u ≠ 0) :
    finrank ℝ (↥(ℝ ∙ u)ᗮ) + 1 = finrank ℝ E := by
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu, add_comm] at h
  exact h

private theorem small_strict (d : ℕ) :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    finrank ℝ V = d → ∀ (I : Type) [Fintype I] (x : I → V),
    (∀ i j, i ≠ j → ⟪x i,x j⟫ < 0) → Fintype.card I ≤ d + 1 := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hd I _ x h
    by_cases nz : ∃ i, x i ≠ 0
    · obtain ⟨i, hi⟩ := nz
      have drop := dim_drop hi
      rw [hd] at drop
      let f := fun j : {j : I // j ≠ i} => shadow (x i) hi (x j.val)
      have bh := ih (finrank ℝ (↥(ℝ ∙ x i)ᗮ)) (by omega) (↥(ℝ ∙ x i)ᗮ) rfl _ f
        (fun j k hjk => lt_of_le_of_lt
          (shadow_le hi (h i j.val (Ne.symm j.property)).le (h i k.val (Ne.symm k.property)).le)
          (h j.val k.val (fun e => hjk (Subtype.ext e))))
      have he : Fintype.card {j : I // j ≠ i} = Fintype.card I - 1 := by
        simp
      omega
    · push Not at nz
      have hc : Fintype.card I ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr
        ⟨fun i j => by by_contra hh; simpa [nz] using h i j hh⟩
      omega


private theorem small_weak (d : ℕ) :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    finrank ℝ V = d → ∀ (I : Type) [Fintype I] (x : I → V),
    (∀ i, x i ≠ 0) → (∀ i j, i ≠ j → ⟪x i,x j⟫ ≤ 0) →
    Fintype.card I ≤ 2*d ∧ (Fintype.card I = 2*d →
      ∀ i, ∃ j, j ≠ i ∧ ∃ c : ℝ, c < 0 ∧ x j = c • x i) := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hd I _ x nz h
    have splitAt : ∀ i : I, Fintype.card I ≤ 2*d ∧ (Fintype.card I = 2*d →
        ∃ j, j ≠ i ∧ ∃ c : ℝ, c < 0 ∧ x j = c • x i) := by
      intro i
      have drop := dim_drop (nz i)
      rw [hd] at drop
      let J := {j : I // j ≠ i}
      let f := fun j : J => shadow (x i) (nz i) (x j.val)
      have he : Fintype.card J = Fintype.card I - 1 := by
        simp [J]
      have hf : ∀ j : J, f j = 0 → ∃ c : ℝ, c < 0 ∧ x j.val = c • x i :=
        fun j => negative_ray (nz i) (nz j.val) (h i j.val (Ne.symm j.property))
      have hk : Fintype.card {j : J // f j = 0} ≤ 1 := by
        apply Fintype.card_le_one_iff_subsingleton.mpr
        constructor
        intro a b
        by_contra hne
        obtain ⟨ca,ha,ea⟩ := hf a.val a.property
        obtain ⟨cb,hb,eb⟩ := hf b.val b.property
        have hab := h a.val.val b.val.val fun e => hne (Subtype.ext (Subtype.ext e))
        rw [ea, eb, real_inner_smul_left, real_inner_smul_right] at hab
        exact (not_lt_of_ge hab) (mul_pos_of_neg_of_neg ha
          (mul_neg_of_neg_of_pos hb (real_inner_self_pos.mpr (nz i))))
      let g := fun j : {j : J // f j ≠ 0} => f j.val
      have hu : ∀ j k, j ≠ k → ⟪g j, g k⟫ ≤ 0 := by
        intro j k jk
        exact (shadow_le (nz i) (h i j.val.val (Ne.symm j.val.property))
          (h i k.val.val (Ne.symm k.val.property))).trans
          (h j.val.val k.val.val fun e => jk (Subtype.ext (Subtype.ext e)))
      have hg := (ih (finrank ℝ (↥(ℝ ∙ x i)ᗮ)) (by omega)
          (↥(ℝ ∙ x i)ᗮ) rfl _ g (fun j => j.property) hu).1
      have hs : Fintype.card {j : J // f j ≠ 0} =
          Fintype.card J - Fintype.card {j : J // f j = 0} :=
        Fintype.card_subtype_compl (fun j => f j = 0)
      refine ⟨by omega, fun heq => ?_⟩
      have hn : 0 < Fintype.card {j : J // f j = 0} := by omega
      obtain ⟨j⟩ := Fintype.card_pos_iff.mp hn
      exact ⟨j.val.val, j.val.property, hf j.val j.property⟩
    refine ⟨?_, fun he i => (splitAt i).2 he⟩
    cases isEmpty_or_nonempty I with
    | inl hh => simp
    | inr hh => exact (splitAt hh.some).1


private theorem fullSet {D N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin D))
    {q : ℝ} (hn : ∀ i, ‖x i‖ ^ 2 = q) (hi : Function.Injective x)
    (nz : ∀ i, x i ≠ 0) (neg : ∀ i j, i ≠ j → ⟪x i,x j⟫ ≤ 0)
    (hs : N = 2*D) (hall : ∀ i, ∃ j, j ≠ i ∧ ∃ c : ℝ, c < 0 ∧ x j = c • x i) :
    orthoplexSubset x (Real.sqrt q) := by
  classical
  have anti : ∀ i, ∃ j, j ≠ i ∧ x j = - x i := by
    intro i
    obtain ⟨j, hj, c, hc, he⟩ := hall i
    refine ⟨j,hj,?_⟩
    have hv : ‖x j‖ = ‖x i‖ := by nlinarith [norm_nonneg (x j), norm_nonneg (x i), hn i, hn j]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_neg hc] at hv
    have h1 : c = -1 := by nlinarith [norm_pos_iff.mpr (nz i)]
    rw [he,h1,neg_one_smul]
  choose σ hσ hx using anti
  have inv : ∀ i, σ (σ i) = i := by
    intro i
    apply hi
    rw [hx, hx, neg_neg]
  let P : Fin N → Prop := fun i => i < σ i
  have fwd : ∀ i, P i → ¬P (σ i) := by
    intro i h
    change ¬σ i < σ (σ i)
    rw [inv]
    exact not_lt.mpr (le_of_lt h)
  have bwd : ∀ i, ¬P i → P (σ i) := by
    intro i h
    change σ i < σ (σ i)
    rw [inv]
    exact lt_of_le_of_ne (le_of_not_gt h) (hσ i)
  let M := {i // P i}
  let A := {i // ¬P i}
  let e : M ≃ A :=
    { toFun := fun i => ⟨σ i.val, fwd i.val i.property⟩
      invFun := fun i => ⟨σ i.val, bwd i.val i.property⟩
      left_inv := fun i => Subtype.ext (inv i.val)
      right_inv := fun i => Subtype.ext (inv i.val) }
  have hcard : Fintype.card M = D := by
    have h0 := Fintype.card_congr e
    have hc : Fintype.card A = Fintype.card (Fin N) - Fintype.card M :=
      Fintype.card_subtype_compl P
    rw [Fintype.card_fin] at hc
    omega
  let u := Fintype.equivFinOfCardEq hcard
  let v := fun k => x (u.symm k).val
  have hr : ∀ i, ‖x i‖ = Real.sqrt q := by
    intro i
    rw [← hn i, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨v,fun k => hr _, ?_, ?_⟩
  · intro k l ne
    let a := u.symm k
    let b := u.symm l
    have ne' : a.val ≠ b.val := fun h => ne (u.symm.injective (Subtype.ext h))
    have neq : a.val ≠ σ b.val := by
      intro h
      have ha : P a.val := a.property
      rw [h] at ha
      exact fwd b.val b.property ha
    have h2 := neg a.val (σ b.val) neq
    rw [hx,inner_neg_right] at h2
    exact le_antisymm (neg _ _ ne') (neg_nonpos.mp h2)
  · intro i
    by_cases h : P i
    · refine ⟨u ⟨i,h⟩,Or.inl ?_⟩
      simp [v]
    · refine ⟨u ⟨σ i,bwd i h⟩, Or.inr ?_⟩
      simp [v,hx]


private theorem vertices {D N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin D))
    {r : ℝ} (hi : Function.Injective x) (hs : orthoplexSubset x r) :
    ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ 0 := by
  obtain ⟨v, _, hv, ha⟩ := hs
  intro i j hij
  obtain ⟨k,hk⟩ := ha i
  obtain ⟨l,hl⟩ := ha j
  by_cases he : k = l
  · subst l
    rcases hk with hk | hk <;> rcases hl with hl | hl
    · exact (hij (hi (hk.trans hl.symm))).elim
    · rw [hk, hl, inner_neg_right, real_inner_self_eq_norm_sq]
      exact neg_nonpos.mpr (sq_nonneg _)
    · rw [hk, hl, inner_neg_left, real_inner_self_eq_norm_sq]
      exact neg_nonpos.mpr (sq_nonneg _)
    · exact (hij (hi (hk.trans hl.symm))).elim
  · rcases hk with hk | hk <;> rcases hl with hl | hl <;>
      rw [hk, hl] <;> simp only [inner_neg_left, inner_neg_right, hv k l he, neg_zero, le_refl]

private theorem rankin {D N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin D))
    {q : ℝ} (hh : D + 1 < N) (hi : Function.Injective x)
    (hn : ∀ i, ‖x i‖ ^ 2 = q) :
    (∃ i j, i ≠ j ∧ (1/2 : ℝ) * ‖x i - x j‖ ^ 2 ≤ q) ∧
    ((∀ i j, i ≠ j → q ≤ (1/2 : ℝ) * ‖x i - x j‖ ^ 2) →
      N ≤ 2*D ∧ (N = 2*D → orthoplexSubset x (Real.sqrt q))) ∧
    ((N ≤ 2*D ∧ orthoplexSubset x (Real.sqrt q)) →
      ∀ i j, i ≠ j → q ≤ (1/2 : ℝ) * ‖x i - x j‖ ^ 2) := by
  have nz : ∀ i, x i ≠ 0 := by
    intro i h0
    have hz := hn i
    rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hz
    have z : ∀ j, x j = 0 := by
      intro j
      exact norm_eq_zero.mp (by nlinarith [hn j])
    have hs : Fintype.card (Fin N) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun a b => hi ((z a).trans (z b).symm)⟩
    rw [Fintype.card_fin] at hs
    omega
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    have hs : ∀ i j, i ≠ j → ⟪x i, x j⟫ < 0 := by
      intro i j hij
      have he := h i j hij
      rw [norm_sub_sq_real, hn i, hn j] at he
      linarith
    have hb := small_strict D _ finrank_euclideanSpace_fin _ x hs
    rw [Fintype.card_fin] at hb
    omega
  · intro h
    have hn' : ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ 0 := by
      intro i j hij
      have he := h i j hij
      rw [norm_sub_sq_real, hn i, hn j] at he
      linarith
    obtain ⟨bound,full⟩ := small_weak D _ finrank_euclideanSpace_fin _ x nz hn'
    rw [Fintype.card_fin] at bound full
    exact ⟨bound, fun he => fullSet x hn hi nz hn' he (full he)⟩
  · intro h i j hij
    rw [norm_sub_sq_real, hn i, hn j]
    linarith [vertices x hi h.2 i j hij]

theorem solution : Audit.A9034.claim_1 := by
  intro m n N hm _ _ hN
  dsimp only
  intro x hx hn
  have hp : 2 ≤ m*(m+1) := by nlinarith
  apply rankin x _ hx hn
  omega

end Sub.S10945
