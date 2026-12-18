import Mathlib
import Audit.A5121
import Audit.A5121s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5121s9

open Finset
open scoped Classical

private theorem distance_agrees {F J : Type} [Field F] [Fintype J] {k : ℕ}
    (C : J → Fin k → F) (d : ℕ) :
    Audit.A5121.exactDist C d ↔ Audit.A5121s9.minimumWeight C d := by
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
    Audit.A5121.rk C univ = Module.finrank F (Submodule.span F (Set.range C)) := by
  unfold Audit.A5121.rk Audit.A5121.space
  rw [Finset.coe_univ, Set.image_univ]

private theorem large_repair {F J : Type} [Field F] [Fintype J] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (r : ℕ) :
    (¬ Audit.A5121.every C r) ↔ ∃ j, ∀ S : Finset J, Audit.A5121s9.repairs C j S → r < S.card := by
  classical
  unfold Audit.A5121.every
  constructor
  · intro h
    obtain ⟨j,hj⟩ := not_forall.mp h
    refine ⟨j, ?_⟩
    intro S hs
    exact Nat.lt_of_not_ge (fun hcard => hj ⟨S,hs.1,hcard,hs.2⟩)
  · intro ⟨j,hj⟩ hall
    obtain ⟨S,hmem,hcard,hspan⟩ := hall j
    exact (Nat.not_lt_of_ge hcard) (hj S ⟨hmem,hspan⟩)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5121.claim_9 ↔ Audit.A5121s9.claim_1 := by
  unfold Audit.A5121.claim_9 Audit.A5121s9.claim_1
  constructor
  · intro h F _ _ J _ _ k r d C hinj hk hspan hmin hr hd hrd hdiv hlen
    rw [← span_range C] at hspan
    have hd' := (distance_agrees C d).mpr hmin
    exact (large_repair C r).mp (h F J k C hinj d r ⟨hk,lt_trans (Nat.zero_lt_succ 1) hd,hspan,hd'.1⟩
      hd' hr hd hrd hdiv hlen)
  · intro h F _ _ J _ _ k C hinj d r hcode hdist hr hd hrd hdiv hlen
    obtain ⟨hk,_,hspan,_⟩ := hcode
    rw [span_range C] at hspan
    exact (large_repair C r).mpr (h F J k r d C hinj hk hspan ((distance_agrees C d).mp hdist)
      hr hd hrd hdiv hlen)

end Sub.S5121s9
