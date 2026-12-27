import Audit.A9798
import Audit.A9798s3
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10061

open Audit.A9798 Audit.A9798s3

theorem frameFromLaw (L : Type) [CompleteLattice L] (law : brouwerLaw L) :
    Order.Frame.MinimalAxioms L := by
  constructor
  intro a s
  obtain ⟨r,hr⟩ := law a (⨆ b ∈ s, a ⊓ b)
  apply (hr (sSup s)).mpr
  exact sSup_le fun b hb => (hr b).mp (le_iSup_of_le b (le_iSup_of_le hb le_rfl))

theorem lawFromFrame (L : Type) [Order.Frame L] : brouwerLaw L := by
  intro a b
  refine ⟨a ⇨ b,fun x => ?_⟩
  rw [inf_comm,le_himp_iff]

theorem solution : Audit.A9798.claim_3 ↔ Audit.A9798s3.claim_1 := by
  constructor
  · intro h L inst nt hb
    letI f := Order.Frame.ofMinimalAxioms (frameFromLaw L hb)
    obtain ⟨⟨U,⟨u,m,c,a⟩,lu⟩,⟨V,⟨v,z,n,d⟩,lv⟩⟩ := h L
    exact ⟨⟨U,⟨⟨u,fun x _ _ t => m x t,c⟩,a⟩,lu⟩,⟨V,⟨⟨v,fun x _ _ t => n x t,d⟩,z⟩,lv⟩⟩
  · intro h L inst nt
    obtain ⟨⟨U,⟨⟨u,m,c⟩,a⟩,lu⟩,⟨V,⟨⟨v,n,d⟩,z⟩,lv⟩⟩ := h L (lawFromFrame L)
    exact ⟨⟨U,⟨u,fun x _ _ t => m x _ _ t,c,a⟩,lu⟩,⟨V,⟨v,z,fun x _ _ t => n x _ _ t,d⟩,lv⟩⟩

end Sub.S10061
