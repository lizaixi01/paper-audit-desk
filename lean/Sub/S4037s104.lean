import Mathlib
import Audit.A4037
import Audit.A4037s104

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4037s104

open Finset
open scoped BigOperators

private abbrev Bit := ZMod 2
private abbrev Word (n : ℕ) := Audit.A4037.gbWord n

private def splitWord (n : ℕ) :
    Word n ≃ₗ[Bit] ((Fin n → Bit) × (Fin n → Bit)) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun p := fun i => (p.1 i, p.2 i)
  left_inv x := rfl
  right_inv p := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def flatten (n : ℕ) : Word n ≃ₗ[Bit] (Fin n ⊕ Fin n → Bit) :=
  (splitWord n).trans (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) Bit Bit).symm

private def crossed (n : ℕ) : Word n ≃ₗ[Bit] (Fin n ⊕ Fin n → Bit) :=
  ((splitWord n).trans (LinearEquiv.prodComm Bit (Fin n → Bit) (Fin n → Bit))).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) Bit Bit).symm

private noncomputable def traceForm (n : ℕ) : LinearMap.BilinForm Bit (Word n) :=
  (dotProductBilin Bit Bit (A := Bit)).compl₁₂ (flatten n).toLinearMap (crossed n).toLinearMap

private theorem form_agrees {n : ℕ} (x y : Word n) :
    traceForm n x y = Audit.A4037.gbDot x y := by
  change (∑ i : Fin n ⊕ Fin n, flatten n x i * crossed n y i) = Audit.A4037.gbDot x y
  unfold Audit.A4037.gbDot Audit.A4037.gbTracePair
  rw [Fintype.sum_sum_type, Finset.sum_add_distrib] <;> rfl

private theorem trace_symm {n : ℕ} (x y : Word n) :
    Audit.A4037.gbDot x y = Audit.A4037.gbDot y x := by
  unfold Audit.A4037.gbDot Audit.A4037.gbTracePair
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (x i).1 (y i).2, mul_comm (x i).2 (y i).1, add_comm]

private theorem trace_nondegenerate (n : ℕ) : (traceForm n).Nondegenerate := by
  constructor
  · intro x hx
    apply (flatten n).injective
    rw [map_zero]
    apply dotProduct_eq_zero
    intro y
    have h := hx ((crossed n).symm y)
    change flatten n x ⬝ᵥ crossed n ((crossed n).symm y) = 0 at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h
  · intro y hy
    apply (crossed n).injective
    rw [map_zero]
    apply dotProduct_eq_zero
    intro x
    rw [dotProduct_comm]
    have h := hy ((flatten n).symm x)
    change flatten n ((flatten n).symm x) ⬝ᵥ crossed n y = 0 at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h

private def codeSpace {n : ℕ} (C : Finset (Word n)) (h : Audit.A4037.gbAdditive C) :
    Submodule Bit (Word n) where
  carrier := (C : Set (Word n))
  zero_mem' := h.1
  add_mem' := fun hu hv => h.2 _ hu _ hv
  smul_mem' := by
    intro a x hx
    rcases (Nat.le_one_iff_eq_zero_or_eq_one).mp (Nat.le_of_lt_succ (ZMod.val_lt a)) with ha | ha
    · rw [(ZMod.val_eq_zero a).mp ha, zero_smul]
      exact h.1
    · have ha' : a = 1 := ZMod.val_injective 2 (ha.trans (ZMod.val_one 2).symm)
      rw [ha', one_smul]
      exact hx

private theorem mem_dual {n : ℕ} (C : Finset (Word n)) (x : Word n) :
    x ∈ Audit.A4037.gbDual C ↔ Audit.A4037s104.q104InDual C x := by
  unfold Audit.A4037.gbDual Audit.A4037s104.q104InDual
  exact ⟨fun hx => (Finset.mem_filter.mp hx).2,
    fun hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩

private theorem dual_card {n k : ℕ} (hk : k ≤ n) (C : Finset (Word n))
    (ha : Audit.A4037.gbAdditive C) (hc : C.card = 2 ^ (n - k)) :
    (Audit.A4037.gbDual C).card = 2 ^ (n + k) := by
  let W := codeSpace C ha
  let B := traceForm n
  have hcard : Nat.card W = C.card := by
    change Nat.card (↥C) = C.card
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hW : Module.finrank Bit W = n - k := by
    rw [Module.natCard_eq_pow_finrank (K := Bit), Nat.card_eq_fintype_card, ZMod.card, hc] at hcard
    exact Nat.pow_right_injective (Nat.le_refl 2) hcard
  have ambient : Module.finrank Bit (Word n) = n + n := by
    rw [(flatten n).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
  have hB : B.Nondegenerate := trace_nondegenerate n
  have dimDual : Module.finrank Bit (B.orthogonal W) = n + k := by
    rw [B.finrank_orthogonal hB, ambient, hW, Nat.add_sub_assoc (Nat.sub_le n k), Nat.sub_sub_self hk]
  let e : (B.orthogonal W) ≃ (↥(Audit.A4037.gbDual C)) := Equiv.subtypeEquivRight (fun v => by
    rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_dual]
    constructor
    · intro h x hx
      change Audit.A4037.gbDot v x = 0
      rw [trace_symm v x, ← form_agrees]
      exact h x hx
    · intro h x hx
      change traceForm n x v = 0
      rw [form_agrees, trace_symm x v]
      exact h x hx)
  calc
    (Audit.A4037.gbDual C).card = Nat.card (↥(Audit.A4037.gbDual C)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = Nat.card (B.orthogonal W) := (Nat.card_congr e).symm
    _ = 2 ^ (n + k) := by
      rw [Module.natCard_eq_pow_finrank (K := Bit), dimDual, Nat.card_eq_fintype_card, ZMod.card]

private theorem weight_agrees {n : ℕ} (x : Word n) :
    Audit.A4037.gbWeight x = Audit.A4037s104.q104Weight x := by
  unfold Audit.A4037.gbWeight Audit.A4037s104.q104Weight
  apply congrArg Finset.card
  ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  rfl

private theorem codes_agree (n : ℕ) (hn : 1 ≤ n) :
    (∃ C, Audit.A4037.gbQCode n 1 5 C) ↔
      ∃ C : Finset (Audit.A4037s104.Q104Word n),
        C.card = 2 ^ (n - 1) ∧
        (fun _ : Fin n => (0, 0)) ∈ C ∧
        (∀ u ∈ C, ∀ v ∈ C, (fun i => ((u i).1 + (v i).1, (u i).2 + (v i).2)) ∈ C) ∧
        (∀ u ∈ C, Audit.A4037s104.q104InDual C u) ∧
        (∀ u, Audit.A4037s104.q104InDual C u → u ∉ C → 5 ≤ Audit.A4037s104.q104Weight u) := by
  constructor
  · rintro ⟨C,_,_,ha,hsub,hC,_,h⟩
    rw [ite_eq_right Nat.one_ne_zero] at h
    refine ⟨C, hC, ha.1, ha.2, ?_, ?_⟩
    · intro u hu
      exact (mem_dual C u).mp (hsub hu)
    · intro u hu hn
      rw [← weight_agrees]
      exact h u ((mem_dual C u).mpr hu) hn
  · rintro ⟨C,hC,hzero,hadd,hsub,h⟩
    have ha : Audit.A4037.gbAdditive C := ⟨hzero,hadd⟩
    have hsub' : Audit.A4037.gbSelfOrthogonal C := by
      intro u hu
      exact (mem_dual C u).mpr (hsub u hu)
    refine ⟨C, hn, Nat.succ_pos _, ha, hsub', hC, dual_card hn C ha hC, ?_⟩
    rw [ite_eq_right Nat.one_ne_zero]
    intro u hu hn
    rw [weight_agrees]
    exact h u ((mem_dual C u).mp hu) hn

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4037.claim_104 ↔ Audit.A4037s104.claim_1 := by
  unfold Audit.A4037.claim_104 Audit.A4037.qfrNoShortK1 Audit.A4037s104.claim_1
  constructor
  · intro first n hpos hle h
    exact first n hle ((codes_agree n hpos).mpr h)
  · intro second n hle h
    obtain ⟨C, hpos, hC⟩ := h
    exact second n hpos hle ((codes_agree n hpos).mp ⟨C,hpos,hC⟩)

end Sub.S4037s104
