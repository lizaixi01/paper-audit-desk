import Audit.A3381
import Audit.A3381s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3381s2

open scoped Classical

theorem faces_eq {n : ℕ} (P : Finset (Fin n) → Prop) (i : ℕ) :
    (Finset.univ.powerset.filter (fun S => P S ∧ S.card = i)).card =
      Audit.A3381s2.faces P i := by
  unfold Audit.A3381s2.faces
  apply congrArg Finset.card
  ext S
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩, fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

theorem independent_count {n : ℕ} (I : Finset (Fin n) → Prop) :
    Audit.A3381.fIN I = Audit.A3381s2.faces I := by
  funext i
  exact faces_eq I i

theorem broken_count {n : ℕ} (I : Finset (Fin n) → Prop) (π : Fin n → ℕ) :
    Audit.A3381.fBC I π = Audit.A3381s2.faces (Audit.A3381s2.noBrokenCircuit I π) := by
  funext i
  exact faces_eq (Audit.A3381.BCFace I π) i

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3381.claim_2 ↔ Audit.A3381s2.claim_1 := by
  unfold Audit.A3381.claim_2 Audit.A3381s2.claim_1
  constructor
  · intro h n I π hp hi hr
    have hc := h n I π hp hi hr
    rw [independent_count I, broken_count I π] at hc
    exact ⟨hc.2,hc.1⟩
  · intro h n I π hp hi hr
    rw [independent_count I, broken_count I π]
    have hc := h n I π hp hi hr
    exact ⟨hc.2,hc.1⟩

end Sub.S3381s2
