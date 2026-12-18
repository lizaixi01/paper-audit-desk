import Audit.A2495
import Audit.A2495s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2495s4

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2495.claim_4 ↔ Audit.A2495s4.claim_1 := by
  classical
  unfold Audit.A2495.claim_4 Audit.A2495s4.claim_1
  constructor
  · intro h p _ s n hs hn hp hg t ht
    letI := Fintype.ofFinite (GaloisField p s)
    have hc : Fintype.card (GaloisField p s) = p^s :=
      (Nat.card_eq_fintype_card (α := GaloisField p s)).symm.trans (GaloisField.card p s (ne_of_gt hs))
    exact h p s n hp hs hn hg (GaloisField p s) hc t ht
  · intro h p s n hp hs hn hg F _ _ hc t ht
    letI : Fact p.Prime := ⟨hp⟩
    letI := Fintype.ofFinite (GaloisField p s)
    have hc' : Fintype.card (GaloisField p s) = p^s :=
      (Nat.card_eq_fintype_card (α := GaloisField p s)).symm.trans (GaloisField.card p s (ne_of_gt hs))
    let e : F ≃+* GaloisField p s := FiniteField.ringEquivOfCardEq (hc.trans hc'.symm)
    have hnt : e t ≠ 0 := fun hz => ht (e.injective (hz.trans e.map_zero.symm))
    obtain ⟨b,hb,hpow⟩ := h p s n hs hn hp hg (e t) hnt
    refine ⟨e.symm b,?_,?_⟩
    · intro hz
      apply hb
      exact (e.apply_symm_apply b).symm.trans ((congrArg e hz).trans e.map_zero)
    · apply e.injective
      rw [map_pow, e.apply_symm_apply]
      exact hpow

end Sub.S2495s4
