import Mathlib
import Audit.A4985
import Audit.A4985s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7608

open Audit.A4985 Audit.A4985s27

theorem order_table : ∀ x y : Fin 10, Audit.A4985s27.below x y ↔ (⟨x⟩ : D21) ≤ (⟨y⟩ : D21) := by
  unfold Audit.A4985s27.below
  decide +kernel

theorem labels_table : ∀ x : Fin 10, x ∈ labels ↔ labels21 x = true := by
  unfold labels
  decide +kernel

theorem solution : Audit.A4985.claim_27 ↔ Audit.A4985s27.claim_1 := by
  constructor
  · intro h x
    rw [labels_table,order_table,order_table]
    exact (h ⟨x⟩).trans ⟨fun q => ⟨bot_le,q⟩,And.right⟩
  intro h x
  have e := h x.id
  rw [labels_table,order_table,order_table] at e
  exact e.trans ⟨And.right,fun q => ⟨bot_le,q⟩⟩

end Sub.S7608
