import Audit.A9798
import Audit.A9798s2
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10054

open Audit.A9798 Audit.A9798s2

theorem distBridge (L : Type) [Lattice L] [OrderTop L] : oneDist L ↔ oneLaw L := by
  constructor
  · intro h c a b hab
    rw [hab, inf_top_eq]
    exact h a b hab c
  · intro h a b hab c
    have h' := h c a b hab
    rwa [hab, inf_top_eq] at h'

theorem topBridge (L : Type) [Lattice L] [OrderTop L] : J (⊤ : L) ↔ topIrred L := by
  constructor <;> intro h x y he <;> exact (h x y he.symm).imp Eq.symm Eq.symm

theorem solution : Audit.A9798.claim_2 ↔ Audit.A9798s2.claim_1 := by
  constructor
  · rintro ⟨good,L,lat,bd,nt,h,k⟩
    refine ⟨?_,⟨L,lat,bd,nt,(distBridge L).mp h,k⟩,?_⟩
    · intro X _ _ _ hd
      exact (distBridge X).mp (good X (Or.inl hd))
    · intro X _ _ _ hj
      exact (distBridge X).mp (good X (Or.inr ((topBridge X).mpr hj)))
  · rintro ⟨hd,⟨L,lat,bd,nt,h,k⟩,hj⟩
    refine ⟨?_,L,lat,bd,nt,(distBridge L).mpr h,k⟩
    intro X _ _ _ hx
    apply (distBridge X).mpr
    exact hx.elim (hd X) (fun hz => hj X ((topBridge X).mp hz))

end Sub.S10054
