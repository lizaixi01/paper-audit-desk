import Audit.A2606
import Audit.A2606s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2606s11

open Matrix Finset

theorem weighing_iff {n k : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) :
    Audit.A2606.weighIs (Fin n) k W ↔ Audit.A2606s11.weighing W k := by
  unfold Audit.A2606.weighIs Audit.A2606s11.weighing
  constructor
  · rintro ⟨h,ht⟩
    refine ⟨?_,ht⟩
    intro i j
    rw [mem_insert,mem_insert,mem_singleton]
    exact h i j
  · rintro ⟨h,ht⟩
    refine ⟨?_,ht⟩
    intro i j
    have hi := h i j
    rw [mem_insert,mem_insert,mem_singleton] at hi
    exact hi

theorem unbiased_iff {n k : ℕ} (W V : Matrix (Fin n) (Fin n) ℤ) :
    Audit.A2606.weighUnb (Fin n) k W V ↔ Audit.A2606s11.unbiased W V k := by
  unfold Audit.A2606.weighUnb Audit.A2606s11.unbiased
  constructor
  · rintro ⟨m,U,hk,hU,hM⟩
    exact ⟨m,U,hk,(weighing_iff U).mp hU,hM⟩
  · rintro ⟨m,U,hk,hU,hM⟩
    exact ⟨m,U,hk,(weighing_iff U).mpr hU,hM⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2606.claim_11 ↔ Audit.A2606s11.claim_1 := by
  unfold Audit.A2606.claim_11 Audit.A2606s11.claim_1 Audit.A2606.mutUnb
  constructor
  · intro h n k S hW hU
    exact h n k S.card S rfl
      ⟨fun W hw => (weighing_iff W).mpr (hW W hw),
        fun W hw V hv hne => (unbiased_iff W V).mpr (hU W hw V hv hne)⟩
  · intro h n k f S hf hS
    rw [← hf]
    exact h n k S (fun W hw => (weighing_iff W).mp (hS.1 W hw))
      (fun W hw V hv hne => (unbiased_iff W V).mp (hS.2 W hw V hv hne))

end Sub.S2606s11
