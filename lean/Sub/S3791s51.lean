import Mathlib
import Audit.A3791
import Audit.A3791s51

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3791s51

open Finset
open scoped Classical

private theorem repairs_agree {F J : Type} [Field F] [Fintype J] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (j : J) (r : ℕ) :
    Audit.A3791.recover C j r ↔ Audit.A3791s51.repairAtMost C j r := by
  exact ⟨fun ⟨S,hj,hle,hspan⟩ => ⟨S,⟨hj,hspan⟩,hle⟩,
    fun ⟨S,⟨hj,hspan⟩,hle⟩ => ⟨S,hj,hle,hspan⟩⟩

private theorem costs_agree {F J : Type} [Field F] [Fintype J] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (j : J) (r : ℕ) :
    Audit.A3791.atCost C j r ↔ Audit.A3791s51.exactLocality C j r := by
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
    (Audit.A3791.partition3 I L H ∧ L.card = k / r ∧ H.card = d - 2 ∧
      (∀ i ∈ I ∪ L, Audit.A3791.atCost C i r) ∧ (∀ i ∈ H, ¬ Audit.A3791.recover C i r)) ↔
      Audit.A3791s51.groupLocalities C I L H r d := by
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
    Audit.A3791.rk C univ = Module.finrank F (Submodule.span F (Set.range C)) := by
  unfold Audit.A3791.rk Audit.A3791.space
  rw [Finset.coe_univ, Set.image_univ]

private theorem info_agrees {F J : Type} [Field F] [Fintype J] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (r : ℕ) :
    Audit.A3791.info C r ↔ Module.finrank F (Submodule.span F (Audit.A3791s51.shortGenerators C r)) = k := by
  have hs : C '' (↑(Audit.A3791.shortSet C r) : Set J) = Audit.A3791s51.shortGenerators C r := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := hx
      change j ∈ univ.filter (fun i => Audit.A3791.recover C i r) at hj
      exact ⟨j,rfl,(repairs_agree C j r).mp (Finset.mem_filter.mp hj).2⟩
    · intro hx
      obtain ⟨j,rfl,hj⟩ := hx
      refine ⟨j,?_,rfl⟩
      change j ∈ univ.filter (fun i => Audit.A3791.recover C i r)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,(repairs_agree C j r).mpr hj⟩
  unfold Audit.A3791.info Audit.A3791.rk Audit.A3791.space
  rw [hs]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3791.claim_51 ↔ Audit.A3791s51.claim_1 := by
  unfold Audit.A3791.claim_51 Audit.A3791s51.claim_1
  constructor
  · intro h F _ _ J _ _ k r d C hinj ⟨hk,hd⟩ hr hdiv hlt hlen hsmall hspan hdist hinfo
    rw [← span_range C] at hspan
    obtain ⟨I,L,H,hpart,hI,hL,hH,hmin,hmax⟩ :=
      h F J k C hinj d r ⟨hk,hd,hspan,hdist⟩ ((info_agrees C r).mpr hinfo) ⟨hr,hdiv,hlt,hlen⟩ hsmall
    exact ⟨I,L,H,hI,(groups_agree C I L H r d).mp ⟨hpart,hL,hH,hmin,hmax⟩⟩
  · intro h F _ _ J _ _ k C hinj d r ⟨hk,hd,hspan,hdist⟩ hinfo ⟨hr,hdiv,hlt,hlen⟩ hsmall
    rw [span_range C] at hspan
    obtain ⟨I,L,H,hI,hgroups⟩ :=
      h F J k r d C hinj ⟨hk,hd⟩ hr hdiv hlt hlen hsmall hspan hdist ((info_agrees C r).mp hinfo)
    obtain ⟨hpart,hL,hH,hmin,hmax⟩ := (groups_agree C I L H r d).mpr hgroups
    exact ⟨I,L,H,hpart,hI,hL,hH,hmin,hmax⟩

end Sub.S3791s51
