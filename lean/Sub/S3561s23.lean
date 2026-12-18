import Audit.A3561
import Audit.A3561s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3561s23

open Finset

theorem expansion_iff {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (P : Finset V) :
    Audit.A3561.GraphBuildReach G t P ↔ Audit.A3561s23.Expansion G t P := by
  constructor
  · intro h
    induction h with
    | base cs hne hcyc hd => exact .start cs hne hcyc hd
    | step h hx ih => exact .extend ih hx
  · intro h
    induction h with
    | start cs hne hcyc hd => exact .base cs hne hcyc hd
    | extend h hx ih => exact .step ih hx

theorem generated_eq {V : Type} [Fintype V] [DecidableEq V]
    (K : Type) [Field K] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Audit.A3561.graphAssStar K G = Audit.A3561s23.generatedPrimes K G := by
  funext t
  apply Set.ext
  intro p
  unfold Audit.A3561.graphAssStar Audit.A3561s23.generatedPrimes
  constructor
  · rintro ⟨hm,P,Q,hr,hsub,hcov,he⟩
    exact ⟨hm,P,Q,(expansion_iff G t P).mp hr,hsub,hcov,he⟩
  · rintro ⟨hm,P,Q,hr,hsub,hcov,he⟩
    exact ⟨hm,P,Q,(expansion_iff G t P).mpr hr,hsub,hcov,he⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3561.claim_23 ↔ Audit.A3561s23.claim_1 := by
  constructor
  · intro h V _ _ K _ G _ N hc hb hs
    have hp := h V K G N hc hb hs
    rw [generated_eq K G] at hp
    exact hp
  · intro h V _ _ K _ G _ N hc hb hs
    have hp := h V K G N hc hb hs
    rw [← generated_eq K G] at hp
    exact hp

end Sub.S3561s23
