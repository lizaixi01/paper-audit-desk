import Audit.A2489
import Audit.A2489s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2489s3

theorem exponentBridge (m : ℕ) :
    Audit.A2489s3.expOddMain m = 2^m+2-2^((m+3)/2) := by
  unfold Audit.A2489s3.expOddMain
  rw [sub_add_eq_add_sub]
  have ha : ((2^m+2 : ℕ) : ℤ) = (2 : ℤ)^m+2 := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  have hb : ((2^((m+3)/2) : ℕ) : ℤ) = (2 : ℤ)^((m+3)/2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [← ha, ← hb, Int.toNat_sub]

theorem polynomialBridge {F G : Type} [Field F] [Field G] (e : F ≃+* G) (d : ℕ) :
    Function.Bijective (fun x : F => x+x^3+x^d) ↔
    Function.Bijective (fun x : G => x+x^3+x^d) := by
  let f := fun x : F => x+x^3+x^d
  let g := fun x : G => x+x^3+x^d
  change Function.Bijective f ↔ Function.Bijective g
  have hc (x : F) : e (f x) = g (e x) := by
    unfold f g
    rw [map_add,map_add,map_pow,map_pow]
  constructor
  · intro hf
    have hg : g = e ∘ f ∘ e.symm := by
      funext x
      change g x = e (f (e.symm x))
      rw [hc, e.apply_symm_apply]
    rw [hg]
    exact e.bijective.comp (hf.comp e.symm.bijective)
  · intro hg
    have hf : f = e.symm ∘ g ∘ e := by
      funext x
      change f x = e.symm (g (e x))
      rw [← hc x, e.symm_apply_apply]
    rw [hf]
    exact e.symm.bijective.comp (hg.comp e.bijective)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2489.claim_3 ↔ Audit.A2489s3.claim_1 := by
  unfold Audit.A2489.claim_3 Audit.A2489s3.claim_1
  constructor
  · intro h m hm
    letI : Fintype (GaloisField 2 m) := Fintype.ofFinite _
    have hcard : Fintype.card (GaloisField 2 m) = 2^m := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m (Nat.ne_of_gt hm.pos)]
    rw [exponentBridge m]
    exact h m hm hm.pos (GaloisField 2 m) hcard
  · intro h m hm hp F _ _ hF
    letI : Fintype (GaloisField 2 m) := Fintype.ofFinite _
    have hcard : Fintype.card (GaloisField 2 m) = 2^m := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m (Nat.ne_of_gt hp)]
    let e : F ≃+* GaloisField 2 m := FiniteField.ringEquivOfCardEq (hF.trans hcard.symm)
    apply (polynomialBridge e _).mpr
    rw [← exponentBridge m]
    exact h m hm

end Sub.S2489s3
