import Mathlib
import Audit.A3500
import Audit.A3500s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3500s11

open scoped BigOperators
universe u

theorem solution : Audit.A3500.claim_11.{u} ↔ Audit.A3500s11.claim_1 := by
  unfold Audit.A3500.claim_11 Audit.A3500s11.claim_1
  constructor
  · intro h n d p M hp hs hm
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    have hsum : (∑ j : ULift.{u} (Fin n), p (e j)) = 1 := by
      rw [e.sum_comp p, hs]
    have h' := h (fun j : ULift.{u} (Fin n) => d (e j))
      (fun j => p (e j)) M (fun j => hp (e j)) hsum (fun j => hm (e j))
    have hsum2 := e.sum_comp (fun i => d i*p i)
    rw [show (∑ j : ULift.{u} (Fin n), d (e j)*p (e j)) = ∑ i : Fin n, d i*p i from hsum2] at h'
    have heq : (∑ i, p i*d i) = ∑ i, d i*p i :=
      Finset.sum_congr rfl (fun i hi => mul_comm _ _)
    rw [heq]
    exact h'
  · intro h I FI d p M hp hs hm
    let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    have hsum : (∑ j : Fin (Fintype.card I), p (e.symm j)) = 1 := by
      rw [e.symm.sum_comp p, hs]
    have h' := h (Fintype.card I) (fun j => d (e.symm j)) (fun j => p (e.symm j))
      M (fun j => hp (e.symm j)) hsum (fun j => hm (e.symm j))
    have hsum2 := e.symm.sum_comp (fun i => p i*d i)
    rw [show (∑ j : Fin (Fintype.card I), p (e.symm j)*d (e.symm j)) = ∑ i : I, p i*d i from hsum2] at h'
    have heq : (∑ i, d i*p i) = ∑ i, p i*d i :=
      Finset.sum_congr rfl (fun i hi => mul_comm _ _)
    rw [heq]
    exact h'

end Sub.S3500s11
