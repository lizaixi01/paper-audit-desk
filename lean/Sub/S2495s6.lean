import Mathlib
import Audit.A2495
import Audit.A2495s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2495s6

private theorem exponent_value : Audit.A2495s6.example_3_1_e = 122 := rfl

private theorem polynomial_roots {F E : Type} [Field F] [Field E] [Fintype F]
    (e : F ≃+* E) :
    letI : DecidableEq F := Classical.decEq F
    (Finset.univ.filter (fun x : F => (x + 1) ^ 122 + x ^ 122 + 1 = 0)).card =
      Nat.card {x : E | (x + 1) ^ 122 + x ^ 122 + 1 = 0} := by
  letI : DecidableEq F := Classical.decEq F
  let S : Finset F := Finset.univ.filter (fun x => (x + 1) ^ 122 + x ^ 122 + 1 = 0)
  have image (x : F) :
      e ((x + 1) ^ 122 + x ^ 122 + 1) = (e x + 1) ^ 122 + (e x) ^ 122 + 1 := by
    rw [map_add e ((x + 1) ^ 122 + x ^ 122) 1, map_add e ((x + 1) ^ 122) (x ^ 122),
      map_pow e (x + 1) 122, map_pow e x 122, map_add e x 1, map_one]
  have roots (x : F) :
      x ∈ S ↔ (e x + 1) ^ 122 + (e x) ^ 122 + 1 = 0 := by
    unfold S
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ x), ← image x, ← map_zero e]
    exact e.injective.eq_iff.symm
  let equiv : ↥S ≃ {x : E | (x + 1) ^ 122 + x ^ 122 + 1 = 0} :=
    { toFun := fun x => ⟨e x.val,(roots x.val).mp x.property⟩
      invFun := fun x => ⟨e.symm x.val,(roots _).mpr (by rw [RingEquiv.apply_symm_apply]; exact x.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val) }
  change S.card = _
  rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr equiv

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2495.claim_6 ↔ Audit.A2495s6.claim_1 := by
  unfold Audit.A2495.claim_6 Audit.A2495s6.claim_1
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : Fintype (GaloisField 3 5) := Fintype.ofFinite _
  have hField : Fintype.card (GaloisField 3 5) = 3 ^ 5 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 5 (Nat.succ_ne_zero 4)
  constructor
  · intro first
    refine ⟨exponent_value, ?_⟩
    rw [exponent_value, ← polynomial_roots (RingEquiv.refl (GaloisField 3 5))]
    exact first (GaloisField 3 5) hField
  · rintro ⟨_,hRoots⟩ F _ _ hF
    let e : F ≃+* GaloisField 3 5 := FiniteField.ringEquivOfCardEq (hF.trans hField.symm)
    rw [polynomial_roots e, ← exponent_value]
    exact hRoots

end Sub.S2495s6
