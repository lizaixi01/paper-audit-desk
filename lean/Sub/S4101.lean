import Mathlib
import Audit.A4065
import Audit.A4065s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4101

open scoped Matrix

theorem solution : Audit.A4065.claim_1 ↔ Audit.A4065s1.claim_1 := by
  have hH : ∀ (F : Type) [Field F] [Fintype F] (n k t h : ℕ) (α v : Fin n → F) (η : F)
      (r : Fin (n - k)) (j : Fin n),
      Audit.A4065s1.Hmat n k t h α v η r j = Audit.A4065.pcmEntry k α v t h η r j := by
    intro F _ _ n k t h α v η r j
    unfold Audit.A4065s1.Hmat Audit.A4065.pcmEntry
    simp only [Audit.A4065s1.uVec, Audit.A4065.uW, Audit.A4065s1.Lcoef,
      Audit.A4065.Lsum, Audit.A4065s1.tildeL]
    rw [div_eq_mul_inv]
  have hcode : ∀ (F : Type) [Field F] [Fintype F] (n k t h : ℕ) (α v : Fin n → F) (η : F),
      Audit.A4065s1.TGRS n k t h α v η = Audit.A4065.tgrsCode k α v t h η := by
    intro F _ _ n k t h α v η
    unfold Audit.A4065s1.TGRS Audit.A4065.tgrsCode
    rw [Matrix.range_mulVecLin (Audit.A4065.tgrsGen k α v t h η)]
    rfl
  have hmul : ∀ (F : Type) [Field F] [Fintype F] (n k t h : ℕ) (α v : Fin n → F) (η : F)
      (c : Fin n → F),
      (Matrix.mulVec (Audit.A4065s1.Hmat n k t h α v η) c = 0) ↔
        (∀ r : Fin (n - k), ∑ j : Fin n, Audit.A4065.pcmEntry k α v t h η r j * c j = 0) := by
    intro F _ _ n k t h α v η c
    constructor
    · intro hm r
      have h1 := congrFun hm r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hH F n k t h α v η r] at h1
      exact h1
    · intro hf
      funext r
      have h1 := hf r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hH F n k t h α v η r]
      exact h1
  constructor
  · intro hO F _ _ n k t h α v η ht hk0 hkt hh hη hα hv c
    have hcard : k ≤ Fintype.card F := by
      have hn : n ≤ Fintype.card F := by
        simpa using Fintype.card_le_of_injective α hα
      omega
    have h0 := hO F n k t h ht hh hkt hcard α v hα hv η hη c
    rw [hcode F n k t h α v η]
    exact h0.trans (hmul F n k t h α v η c).symm
  · intro hS F _ _ n k t h ht hh hkt hcard α v hα hv η hη c
    have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le h) hh
    have h0 := hS F n k t h α v η ht hk0 hkt hh hη hα hv c
    rw [← hcode F n k t h α v η]
    exact h0.trans (hmul F n k t h α v η c)

end Sub.S4101
