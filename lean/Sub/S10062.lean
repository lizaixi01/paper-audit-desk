import Audit.A9798
import Audit.A9798s4
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10062

open Audit.A9798 Audit.A9798s4

theorem solution : Audit.A9798.claim_4 ↔ Audit.A9798s4.claim_1 := by
  constructor
  · rintro h L _ _ _ ⟨T,⟨⟨u,m,c⟩,z⟩,j⟩ x a b hab
    rw [hab, inf_top_eq]
    exact h L ⟨T,⟨u,z,fun y _ _ t => m y _ _ t,c⟩,j⟩ a b hab x
  · rintro h L _ _ _ ⟨T,⟨u,z,m,c⟩,j⟩ a b hab x
    have h' := h L ⟨T,⟨⟨u,fun y _ _ t => m y t,c⟩,z⟩,j⟩ x a b hab
    rwa [hab, inf_top_eq] at h'

end Sub.S10062
