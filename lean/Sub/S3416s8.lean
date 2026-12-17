import Mathlib
import Audit.A3416
import Audit.A3416s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3416s8

set_option maxHeartbeats 100000 in
private theorem rank_zero_of_transcendental {F E : Type} [Field F] [Field E] [Algebra F E]
    (S : Set E) (x : E) (hx : x ∈ S) (hn : ¬ IsIntegral F x) :
    Module.finrank F (IntermediateField.adjoin F S) = 0 := by
  apply Module.finrank_of_not_finite
  intro hf
  letI : Module.Finite F (IntermediateField.adjoin F S) := hf
  let y : IntermediateField.adjoin F S := ⟨x, IntermediateField.subset_adjoin F S hx⟩
  exact hn (IntermediateField.isIntegral_iff.mp (IsIntegral.of_finite F y))

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3416.claim_8 ↔ Audit.A3416s8.claim_1 := by
  unfold Audit.A3416.claim_8 Audit.A3416s8.claim_1
  constructor
  · intro first F E _ _ _ _ n a
    by_cases h : ∀ i : Fin n, IsIntegral F (a i)
    · exact first F E n a h
    · obtain ⟨i,hi⟩ := not_forall.mp h
      have hl := rank_zero_of_transcendental (F := F) (Set.range a) (a i) ⟨i,rfl⟩ hi
      have hr := rank_zero_of_transcendental (F := F) {a i} (a i) (Set.mem_singleton _) hi
      have hsum : Finset.univ.lcm (fun i : Fin n =>
          Module.finrank F (IntermediateField.adjoin F ({a i} : Set E))) = 0 :=
        Finset.lcm_eq_zero_iff.mpr ⟨i, Finset.mem_univ i, hr⟩
      exact hl.trans hsum.symm
  · intro second F E _ _ _ _ n a _
    exact second n a

end Sub.S3416s8
