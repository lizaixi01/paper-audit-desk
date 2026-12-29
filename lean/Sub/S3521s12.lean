import Mathlib
import Audit.A3521
import Audit.A3521s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3521s12

open Audit.A3521s12 Finset
variable {D : ℕ} [NeZero D]

private noncomputable def asCharacter (k : Fin D) : AddChar (ZMod D) ℂ :=
  ZMod.stdAddChar.mulShift (k.val : ZMod D)

private theorem charBij : Function.Bijective (asCharacter (D := D)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp [ZMod.card]⟩
  intro k l h
  have he := congrArg (fun χ : AddChar (ZMod D) ℂ => χ 1) h
  simp only [asCharacter, AddChar.mulShift_apply, mul_one] at he
  have hv := congrArg ZMod.val (ZMod.injective_stdAddChar he)
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt k.isLt,ZMod.val_natCast_of_lt l.isLt] using hv

private theorem value (k : Fin D) (x : ZMod D) :
    asCharacter k x = charValue D k x := by
  have e := ZMod.stdAddChar_coe (N := D) ((k.val : ℤ) * (x.val : ℤ))
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast, ZMod.natCast_zmod_val] at e
  rw [asCharacter, AddChar.mulShift_apply, e,charValue]
  congr 1
  push_cast
  ring

private theorem reindex (a b c : ZMod D) :
    (∑ k : Fin D, (charValue D k a * star (charValue D k b) +
      charValue D k b * star (charValue D k c) + charValue D k a * star (charValue D k c))) =
    (∑ χ : AddChar (ZMod D) ℂ, (χ a * (starRingEnd ℂ) (χ b) + χ b * (starRingEnd ℂ) (χ c) +
      χ a * (starRingEnd ℂ) (χ c))) := by
  apply Fintype.sum_equiv (Equiv.ofBijective asCharacter charBij)
  intro k
  simp only [Equiv.ofBijective_apply,value,Complex.star_def]

private theorem smallD (hd : ¬3 ≤ D) (a b c : ZMod D) :
    a = b ∨ b = c ∨ a = c := by
  have ha := a.val_lt
  have hb := b.val_lt
  have hc := c.val_lt
  have h : a.val = b.val ∨ b.val = c.val ∨ a.val = c.val := by omega
  rcases h with h|h|h
  · exact Or.inl (ZMod.val_injective D h)
  · exact Or.inr (Or.inl (ZMod.val_injective D h))
  · exact Or.inr (Or.inr (ZMod.val_injective D h))

theorem solution : Audit.A3521.claim_12 ↔ Audit.A3521s12.claim_1 := by
  constructor
  · intro h D _ hd a b c
    simp only [one_div,reindex,@or_comm (a=c) (b=c)]
    apply h D a b c
    intro u
    simpa [ZMod.card] using AddChar.sum_apply_eq_ite u
  · intro h D _ a b c ortho
    by_cases hd : 3 ≤ D
    · have e := h D hd a b c
      simp only [one_div,reindex,@or_comm (a=c) (b=c)] at e
      exact e
    have hr : 0 < ringChar (ZMod D) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos D
    have term (x y : ZMod D) :
        (∑ χ : AddChar (ZMod D) ℂ, χ x * (starRingEnd ℂ) (χ y)) =
          if x = y then (D:ℂ) else 0 := by
      simp only [AddChar.starComp_apply hr, AddChar.inv_apply,← AddChar.map_add_eq_mul,
        ← sub_eq_add_neg,ortho,sub_eq_zero]
    rw [sum_add_distrib,sum_add_distrib,term,term,term]
    have nz : (D:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
    have cases' := smallD hd a b c
    split_ifs <;> first | (exfalso; grind) | (field_simp; ring)

end Sub.S3521s12
