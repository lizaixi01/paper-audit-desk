import Mathlib
import Audit.A5121
import Audit.A5121s51

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5121s51

open Finset
open scoped Classical

private theorem repairs_agree {F J : Type} [Field F] [Fintype J] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (j : J) (r : ℕ) :
    Audit.A5121.recover C j r ↔ Audit.A5121s51.repairAtMost C j r := by
  exact ⟨fun ⟨S,hj,hle,hspan⟩ => ⟨S,⟨hj,hspan⟩,hle⟩,
    fun ⟨S,⟨hj,hspan⟩,hle⟩ => ⟨S,hj,hle,hspan⟩⟩

private theorem costs_agree {F J : Type} [Field F] [Fintype J] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (j : J) (r : ℕ) :
    Audit.A5121.atCost C j r ↔ Audit.A5121s51.exactLocality C j r := by
  constructor
  · intro ⟨hrecover,hmin⟩
    obtain ⟨S,hS,hle⟩ := (repairs_agree C j r).mp hrecover
    refine ⟨⟨S,hS,le_antisymm hle (hmin S.card ((repairs_agree C j S.card).mpr ⟨S,hS,le_rfl⟩))⟩, ?_⟩
    intro m hm
    obtain ⟨T,hT,rfl⟩ := hm
    exact hmin T.card ((repairs_agree C j T.card).mpr ⟨T,hT,le_rfl⟩)
  · intro h
    constructor
    · obtain ⟨S,hS,hsize⟩ := h.1
      exact (repairs_agree C j r).mpr ⟨S,hS,le_of_eq hsize⟩
    · intro s hs
      obtain ⟨T,hT,hle⟩ := (repairs_agree C j s).mp hs
      exact le_trans (h.2 ⟨T,hT,rfl⟩) hle

private theorem groups_agree {F J : Type} [Field F] [Fintype J] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (I L H : Finset J) (r d : ℕ) :
    (Audit.A5121.partition3 I L H ∧ L.card = k / r ∧ H.card = d - 2 ∧
      (∀ i ∈ I ∪ L, Audit.A5121.atCost C i r) ∧ (∀ i ∈ H, ¬ Audit.A5121.recover C i r)) ↔
      Audit.A5121s51.groupLocalities C I L H r d := by
  constructor
  · intro ⟨⟨hIL,hIH,hLH,hu⟩,hl,hh,hsmall,hlarge⟩
    refine ⟨hu,hIL,hLH,hIH,hl,hh,?_,?_,?_⟩
    · intro i hi
      exact (costs_agree C i r).mp (hsmall i (Finset.mem_union_left L hi))
    · intro i hi
      exact (costs_agree C i r).mp (hsmall i (Finset.mem_union_right I hi))
    · intro i hi S hS
      exact Nat.lt_of_not_ge (fun hle => hlarge i hi ((repairs_agree C i r).mpr ⟨S,hS,hle⟩))
  · intro ⟨hu,hIL,hLH,hIH,hl,hh,hinfo,hlocal,hlarge⟩
    refine ⟨⟨hIL,hIH,hLH,hu⟩,hl,hh,?_,?_⟩
    · intro i hi
      apply (costs_agree C i r).mpr
      rcases Finset.mem_union.mp hi with hin | hloc
      · exact hinfo i hin
      · exact hlocal i hloc
    · intro i hi hrepair
      obtain ⟨S,hS,hle⟩ := (repairs_agree C i r).mp hrepair
      exact (Nat.not_lt_of_ge hle) (hlarge i hi S hS)

private theorem span_range {F J : Type} [Field F] [Fintype J] {k : ℕ}
    (C : J → Fin k → F) :
    Audit.A5121.rk C univ = Module.finrank F (Submodule.span F (Set.range C)) := by
  unfold Audit.A5121.rk Audit.A5121.space
  rw [Finset.coe_univ, Set.image_univ]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5121.claim_51 ↔ Audit.A5121s51.claim_1 := by
  unfold Audit.A5121.claim_51 Audit.A5121s51.claim_1
  constructor
  · intro h F _ _ J _ _ k r d C B ⟨hk,hd⟩ hr hdiv hlt hlen hsmall hspan hdist hsys
    rw [← span_range C] at hspan
    have hlo : Audit.A5121.distAtLeast C d := fun x hx => hdist.2 ⟨x,hx,rfl⟩
    obtain ⟨L,H,hgroups⟩ := h F J k C B d r ⟨hk,hd,hspan,hlo⟩ ⟨hlo,hdist.1⟩
      ⟨fun j => (hsys j).1, fun j => (repairs_agree C (B j) r).mpr (hsys j).2⟩
      ⟨hr,hdiv,hlt,hlen⟩ hsmall
    exact ⟨L,H,(groups_agree C (univ.image B) L H r d).mp hgroups⟩
  · intro h F _ _ J _ _ k C B d r ⟨hk,hd,hspan,_⟩ ⟨hlo,hhit⟩ ⟨hsys,hlocal⟩ ⟨hr,hdiv,hlt,hlen⟩ hsmall
    rw [span_range C] at hspan
    have minWeight : IsLeast {m : ℕ | ∃ x : Fin k → F, x ≠ 0 ∧ Audit.A5121s51.encodedWeight C x = m} d := by
      refine ⟨hhit, ?_⟩
      intro m hm
      obtain ⟨x,hx,hw⟩ := hm
      change d ≤ m
      rw [← hw]
      exact hlo x hx
    obtain ⟨L,H,hgroups⟩ := h F J k r d C B ⟨hk,hd⟩ hr hdiv hlt hlen hsmall hspan minWeight
      (fun j => ⟨hsys j,(repairs_agree C (B j) r).mp (hlocal j)⟩)
    exact ⟨L,H,(groups_agree C (univ.image B) L H r d).mpr hgroups⟩

end Sub.S5121s51
