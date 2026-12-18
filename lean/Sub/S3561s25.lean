import Audit.A3561
import Audit.A3561s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3561s25

open Finset

theorem expansion_iff {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (t : ℕ) (P : Finset V) :
    Audit.A3561.LoopedBuildReach G L t P ↔ Audit.A3561s25.Expansion G L t P := by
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
    (K : Type) [Field K] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D L : Finset V) (I : Ideal (MvPolynomial V K)) :
    Audit.A3561.loopedAssStar K G D L I = Audit.A3561s25.generatedPrimes K G D L I := by
  funext t
  apply Set.ext
  intro p
  unfold Audit.A3561.loopedAssStar Audit.A3561s25.generatedPrimes
  constructor
  · rintro ⟨hm,P,Q,hr,hcov,he⟩
    exact ⟨hm,P,Q,(expansion_iff G L t P).mp hr,hcov,he⟩
  · rintro ⟨hm,P,Q,hr,hcov,he⟩
    exact ⟨hm,P,Q,(expansion_iff G L t P).mpr hr,hcov,he⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3561.claim_25 ↔ Audit.A3561s25.claim_1 := by
  unfold Audit.A3561.claim_25 Audit.A3561s25.claim_1
  dsimp only
  constructor
  · intro h V _ _ K _ G _ L s N hpos hi hn hc ho hs
    have hp := h V K G L s N hpos hi hn hc ho hs
    rw [generated_eq K G] at hp
    exact hp
  · intro h V _ _ K _ G _ L s N hpos hi hn hc ho hs
    have hp := h V K G L s N hpos hi hn hc ho hs
    rw [← generated_eq K G] at hp
    exact hp

end Sub.S3561s25
