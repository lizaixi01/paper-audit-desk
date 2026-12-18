import Mathlib
import Audit.A4016
import Audit.A4016s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4016s1

open Finset
open scoped Classical

private theorem distance_agrees {F J : Type} [Field F] [Fintype J] {k : ℕ}
    (C : J → Fin k → F) (d : ℕ) :
    Audit.A4016.exactDist C d ↔ Audit.A4016s1.minimumWeight C d := by
  constructor
  · intro h
    obtain ⟨hlow,hmin⟩ := h
    refine ⟨hmin, ?_⟩
    intro w hw
    obtain ⟨x,hx,rfl⟩ := hw
    exact hlow x hx
  · intro h
    exact ⟨fun x hx => h.2 ⟨x,hx,rfl⟩, h.1⟩

private theorem span_range {F J : Type} [Field F] [Fintype J] {k : ℕ}
    (C : J → Fin k → F) :
    Audit.A4016.rk C univ = Module.finrank F (Submodule.span F (Set.range C)) := by
  unfold Audit.A4016.rk Audit.A4016.space
  rw [Finset.coe_univ, Set.image_univ]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4016.claim_1 ↔ Audit.A4016s1.claim_1 := by
  unfold Audit.A4016.claim_1 Audit.A4016s1.claim_1
  constructor
  · intro h F _ _ J _ _ k d C hinj hspan hk hd hn
    rw [← span_range C] at hspan
    have h := h F J k C hk hinj hspan d hd hn
    constructor
    · intro hmin S hs hr
      exact h.mp ((distance_agrees C d).mpr hmin) S hs ((Nat.lt_iff_le_pred hk).mp hr)
    · intro hsub
      exact (distance_agrees C d).mp (h.mpr (fun S hs hr => hsub S hs ((Nat.lt_iff_le_pred hk).mpr hr)))
  · intro h F _ _ J _ _ k C hk hinj hspan d hd hn
    rw [span_range C] at hspan
    have h := h F J k d C hinj hspan hk hd hn
    constructor
    · intro hmin S hs hr
      exact h.mp ((distance_agrees C d).mp hmin) S hs ((Nat.lt_iff_le_pred hk).mpr hr)
    · intro hsub
      exact (distance_agrees C d).mpr (h.mpr (fun S hs hr => hsub S hs ((Nat.lt_iff_le_pred hk).mp hr)))

end Sub.S4016s1
