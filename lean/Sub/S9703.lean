import Mathlib
import Audit.A3537

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9703

open Audit.A3537 Polynomial

theorem solution : Audit.A3537.claim_7 := by
  intro F _ _ ξ hξ hg n hn lam hlam h
  obtain ⟨e, _⟩ := h
  let I := Ideal.span {X ^ n - C lam}
  let J := Ideal.span {X ^ n - C (1 : F)}
  have heval : ∀ p ∈ J, evalRingHom (1 : F) p = 0 := by
    intro p hp
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp
  let ev := Ideal.Quotient.lift J (evalRingHom (1 : F)) heval
  let z : QAlg F n lam := Ideal.Quotient.mk I X
  have hz : z ^ n = algebraMap F (QAlg F n lam) lam := by
    have h0 : Ideal.Quotient.mk I (X ^ n - C lam) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [map_sub, map_pow, sub_eq_zero] at h0
    exact h0.trans (algebraMap_quot_C I lam).symm
  have hh : (ev (e.symm z)) ^ n = lam := by
    rw [← map_pow, ← map_pow, hz, e.symm.commutes, algebraMap_quot_C]
    exact (Ideal.Quotient.lift_mk J (evalRingHom (1 : F)) heval).trans eval_C
  refine ⟨(ev (e.symm z))⁻¹, inv_ne_zero ?_, ?_⟩
  · intro h0
    rw [h0, zero_pow hn.ne'] at hh
    exact hlam hh.symm
  · rw [inv_pow, hh, inv_mul_cancel₀ hlam]

end Sub.S9703
