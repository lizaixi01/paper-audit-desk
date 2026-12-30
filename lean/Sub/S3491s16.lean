import Mathlib
import Audit.A3491
import Audit.A3491s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3491s16

open Finset
open scoped Classical
open Audit.A3491 Audit.A3491s16

variable {G : Type} [AddCommGroup G] [Fintype G]

private noncomputable def chars (A : Type) [AddCommGroup A] [Fintype A] :
    DualGroup A ≃ AddChar A ℂ := Additive.toMul.trans AddChar.circleEquivComplex.toEquiv

private theorem asSets (A : Type) [Fintype A] :
    Function.Surjective (fun S : Finset A => (S : Set A)) :=
  fun S => ⟨S.toFinset, Set.coe_toFinset S⟩

private theorem asChars (A : Type) [AddCommGroup A] [Fintype A] :
    Function.Surjective (fun Γ : Finset (DualGroup A) =>
      (↑(Γ.map (chars A).toEmbedding) : Set (AddChar A ℂ))) :=
  (asSets (AddChar A ℂ)).comp (chars A).finsetCongr.surjective

private theorem cardOf (B : Finset G) : absSetR (B : Set G) = B.card := by
  simp [absSetR, Nat.card_eq_fintype_card]

private theorem addSet (B C : Finset G) :
    sumSet (B : Set G) (C : Set G) = (sumset2 B C : Set G) := by
  ext x
  simp only [sumSet, sumset2, Set.mem_setOf_eq, Finset.mem_coe, mem_image₂]

private theorem sameL (x : ℝ) : Lfun x = calL x := by simp [Lfun, calL, one_div]
private theorem sameSym (B : Finset G) : isSymmetric (B : Set G) ↔ IsSymmetric B := Iff.rfl
private theorem sameTrans (B : Finset G) (x : G) :
    subTranslate (B : Set G) x = ((B.image (· - x)) : Set G) := by
  simp [subTranslate]

private theorem sameControl (B : Finset G) (Γ : Finset (DualGroup G)) (r : ℝ) :
    hasControl (B : Set G) (↑(Γ.map (chars G).toEmbedding)) r ↔ HasControl B Γ r := by
  unfold hasControl HasControl
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [(chars G).surjective.forall]
  simp only [Finset.mem_coe,
    show ∀ γ, chars G γ ∈ Γ.map (chars G).toEmbedding ↔ γ ∈ Γ from fun _ => mem_map' _]
  rfl

private theorem sameInd (B : Finset G) (x : G) :
    indFun B x = (indR (B : Set G) x : ℂ) := by
  by_cases hx : x ∈ B <;> simp [indFun, indR, hx]

private theorem sameConv (A B C : Finset G) :
    innerConv (A : Set G) B C =
      (innerCount G (convFun G (indFun A) (indFun B)) (indFun C)).re := by
  unfold innerConv innerCount convFun
  simp only [Finset.sum_mul, sameInd, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  refine Fintype.sum_congr _ _ fun x => Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_
  simp [sub_sub_cancel]

private def oldR (B B' A₁ A₂ A₃ : Finset G) (α₁ α₂ α₃ α : ℝ) : Prop :=
    ((sumset2 B' B \ B).card : ℝ) ≤ (2 : ℝ) ^ (-(2 : ℤ)) * α * (B.card : ℝ) →
    (innerCount G (convFun G (indFun A₁) (indFun A₂)) (indFun A₃)).re ≥
      (2 : ℝ) ^ (-(2 : ℤ)) * α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) ∨
    ∃ Λ : Finset (DualGroup G),
      (Λ.card : ℝ) ≤ (2 : ℝ) ^ 19 * calL α * α⁻¹ ∧
      ∀ B'' : Finset G,
        IsSymmetric B'' →
        HasControl B'' Λ ((4 * (Λ.card : ℝ))⁻¹) →
        ((sumset2 (sumset2 B'' B'') B \ B).card : ℝ) ≤ (2 : ℝ) ^ (-(19 : ℤ)) * α * (B.card : ℝ) →
        ((sumset2 B'' B' \ B').card : ℝ) ≤
          (2 : ℝ) ^ (-(4 : ℤ)) * Real.exp (-((2 : ℝ) ^ 5 * (calL α) ^ 2)) * (B'.card : ℝ) →
        ∃ x : G,
          (((A₂.image (· - x)) ∩ B'').card : ℝ) ≥ (1 + (2 : ℝ) ^ (-(18 : ℤ))) * α₂ * (B''.card : ℝ) ∨
          (((A₃.image (· - x)) ∩ B'').card : ℝ) ≥ (1 + (2 : ℝ) ^ (-(18 : ℤ))) * α₃ * (B''.card : ℝ)

private def newR (B B' A1 A2 A3 : Set G) (α1 α2 α3 α : ℝ) : Prop :=
    absSetR (sumSet B' B \ B) ≤ ((2 : ℝ)^2)⁻¹ * α * absSetR B →
    (innerConv A1 A2 A3 ≥ ((2 : ℝ)^2)⁻¹ * α1 * α2 * α3 * absSetR B * absSetR B' ∨
      ∃ Λ : Set (AddChar G ℂ), Λ.Finite ∧ ∃ d : ℕ, d = Nat.card Λ ∧ (d : ℝ) ≤ (2 : ℝ)^19 * Lfun α * α⁻¹ ∧
        ∀ B'' : Set G, isSymmetric B'' →
          hasControl B'' Λ ((4 * (d : ℝ))⁻¹) →
          absSetR (sumSet (sumSet B'' B'') B \ B) ≤ ((2 : ℝ)^19)⁻¹ * α * absSetR B →
          absSetR (sumSet B'' B' \ B') ≤ ((2 : ℝ)^4)⁻¹ * Real.exp (- (2 : ℝ)^5 * (Lfun α) ^ 2) * absSetR B' →
          ∃ x : G, ∃ i : ℕ, (i = 2 ∨ i = 3) ∧
            absSetR (subTranslate (if i = 2 then A2 else A3) x ∩ B'') ≥
              (1 + ((2 : ℝ)^18)⁻¹) * (if i = 2 then α2 else α3) * absSetR B'')

private theorem pick (p : ℕ → Prop) : (∃ i, (i = 2 ∨ i = 3) ∧ p i) ↔ p 2 ∨ p 3 := by
  constructor
  · rintro ⟨i, rfl | rfl, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨2,Or.inl rfl,h⟩
    · exact ⟨3,Or.inr rfl,h⟩

private theorem sameRank (L : Finset (DualGroup G)) :
    Nat.card (↑(L.map (chars G).toEmbedding) : Set (AddChar G ℂ)) = L.card := by
  simp [Nat.card_eq_fintype_card]
  exact Finset.card_image_of_injective _ (chars G).injective

private theorem zNat (n : ℕ) : (2:ℝ)^(-(n : ℤ)) = ((2:ℝ)^n)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

private theorem bridge (B C D E F : Finset G) (a b c r : ℝ) :
    newR (B : Set G) C D E F a b c r ↔ oldR B C D E F a b c r := by
  unfold newR oldR
  have h2 : (2:ℝ)^(-(2:ℤ)) = ((2:ℝ)^(2:ℕ))⁻¹ := zNat 2
  have h4 : (2:ℝ)^(-(4:ℤ)) = ((2:ℝ)^(4:ℕ))⁻¹ := zNat 4
  have h18 : (2:ℝ)^(-(18:ℤ)) = ((2:ℝ)^(18:ℕ))⁻¹ := zNat 18
  have h19 : (2:ℝ)^(-(19:ℤ)) = ((2:ℝ)^(19:ℕ))⁻¹ := zNat 19
  simp only [(asChars G).exists, Finset.finite_toSet, true_and, sameRank, exists_eq_left,
    (asSets G).forall, addSet, ← Finset.coe_sdiff, ← Finset.coe_inter, cardOf,
    sameConv, sameL, sameControl, sameSym, sameTrans, pick, if_true,
    if_neg (show (3:ℕ) ≠ 2 by decide), neg_mul, h2, h4, h18, h19]

private theorem convPos (A B C : Set G) : 0 ≤ innerConv A B C := by
  have nonneg (D : Set G) (x : G) : 0 ≤ indR D x := by
    by_cases hx : x ∈ D <;> simp [indR,hx]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (nonneg _ _) (nonneg _ _)) (nonneg _ _)

private theorem forward (h : Audit.A3491.claim_16) : Audit.A3491s16.claim_1 := by
  intro A _ _ _ C B D E F a b c hC hD hE hF ha hb hc
  obtain rfl := ha
  obtain rfl := hb
  obtain rfl := hc
  by_cases hn : D.Nonempty ∧ E.Nonempty ∧ F.Nonempty
  · obtain ⟨nd,ne,nf⟩ := hn
    have nc := nd.mono hD
    have nb := nc.mono hC
    let u := (absSetR D / absSetR C)
    let v := (absSetR E / absSetR B)
    let w := (absSetR F / absSetR B)
    let r := (2:ℝ)⁻¹ * min (((2:ℝ)^5)⁻¹) (min u (min v w))
    change newR B C D E F u v w r
    have t := h A B.toFinset C.toFinset D.toFinset E.toFinset F.toFinset
      (by simpa) (by simpa) (by simpa) (by simpa)
      (by simpa) (by simpa) (by simpa) (by simpa) (by simpa)
    have hx := (bridge B.toFinset C.toFinset D.toFinset E.toFinset F.toFinset u v w r).mpr
    simp only [Set.coe_toFinset] at hx
    apply hx
    have hc' (S : Set A) : absSetR S = S.toFinset.card := by
      simpa only [Set.coe_toFinset] using (cardOf S.toFinset)
    unfold r u v w
    simp only [hc', ← show (2:ℝ)^(-(5:ℤ)) = ((2:ℝ)^(5:ℕ))⁻¹ from zNat 5]
    exact t
  · intro _ _
    left
    simp only [not_and_or, Set.not_nonempty_iff_eq_empty] at hn
    have he : absSetR (∅ : Set A) = 0 := by simp [absSetR]
    rcases hn with rfl | rfl | rfl <;> simp only [he,zero_div,mul_zero,zero_mul] <;> exact convPos _ _ _

private theorem backward (h : Audit.A3491s16.claim_1) : Audit.A3491.claim_16 := by
  intro A _ _ B C D E F hC hD hE hF _ _ _ _ _
  let u := (D.card : ℝ) / (C.card : ℝ)
  let v := (E.card : ℝ) / (B.card : ℝ)
  let w := (F.card : ℝ) / (B.card : ℝ)
  let r := (2:ℝ)⁻¹ * min (((2:ℝ)^5)⁻¹) (min u (min v w))
  have t := h A (C : Set A) B D E F u v w (coe_subset.mpr hC)
    (coe_subset.mpr hD) (coe_subset.mpr hE) (coe_subset.mpr hF)
    (by rw [cardOf, cardOf]) (by rw [cardOf, cardOf]) (by rw [cardOf, cardOf])
  have hr := (bridge B C D E F u v w r).mp t
  unfold r at hr
  rw [← show (2:ℝ)^(-(5:ℤ)) = ((2:ℝ)^(5:ℕ))⁻¹ from zNat 5] at hr
  exact hr

theorem solution : Audit.A3491.claim_16 ↔ Audit.A3491s16.claim_1 := ⟨forward,backward⟩

end Sub.S3491s16
