import Mathlib
import Audit.A5121
import Audit.A5121s43

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5121s43

open Finset
open scoped Classical

private theorem new_element {J : Type} [DecidableEq J] (E A : Finset J) :
    (E \ A).Nonempty ↔ ∃ x ∈ E, x ∉ A :=
  ⟨fun ⟨x,h⟩ => ⟨x,Finset.mem_sdiff.mp h⟩, fun ⟨x,hE,hA⟩ => ⟨x,Finset.mem_sdiff.mpr ⟨hE,hA⟩⟩⟩

private noncomputable def shortColumns {F J : Type} [Field F] [Fintype J] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (r : ℕ) : Finset J :=
  univ.filter fun j => ∃ A : Finset J, j ∉ A ∧ A.card ≤ r ∧ C j ∈ Submodule.span F (C '' (A : Set J))

private theorem information_agrees {F J : Type} [Field F] [Fintype J] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (r : ℕ) :
    Audit.A5121.info C r ↔ Module.finrank F (Submodule.span F (C '' (shortColumns C r : Set J))) = k := by
  have equalColumns : Audit.A5121.shortSet C r = shortColumns C r := by
    ext i
    unfold Audit.A5121.shortSet shortColumns
    constructor
    · intro h
      exact Finset.mem_filter.mpr (Finset.mem_filter.mp h)
    · intro h
      exact Finset.mem_filter.mpr (Finset.mem_filter.mp h)
  unfold Audit.A5121.info Audit.A5121.rk Audit.A5121.space
  rw [equalColumns]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5121.claim_43 ↔ Audit.A5121s43.claim_1 := by
  unfold Audit.A5121.claim_43 Audit.A5121s43.claim_1
  constructor
  · intro first F _ _ J _ _ k d r l C S E hC hk hd hspan hdist hhit hr hinfo hzero hpre
      hlast hedge hnew hfull hpartial hfinish
    have hcut : Audit.A5121.cutSteps C r l S E := by
      refine ⟨⟨hzero,?_⟩,hlast,hedge,(new_element (E l) (S l)).mp hnew,hfull,hpartial,hfinish⟩
      intro i hi
      obtain ⟨h1,h2,h3,h4,h5⟩ := hpre ⟨i,hi⟩
      exact ⟨h1,h2,(new_element (E i) (S i)).mp h3,h4,h5⟩
    have h := first F J k C d r l S E hC ⟨hk,hd,hspan,hdist⟩ ⟨hdist,hhit⟩ hr ((information_agrees C r).mpr hinfo) hcut
    exact ⟨h.1,h.2.1.symm,h.2.2⟩
  · intro second F _ _ J _ _ k C d r l S E hC hcode hdist hr hinfo hcut
    obtain ⟨hk,hd,hspan,hbound⟩ := hcode
    obtain ⟨⟨hzero,hpre⟩,hlast,hedge,hnew,hfull,hpartial,hfinish⟩ := hcut
    have h := second F J k d r l C S E hC hk hd hspan hbound hdist.2 hr ((information_agrees C r).mp hinfo) hzero
      (fun i => by
        obtain ⟨h1,h2,h3,h4,h5⟩ := hpre i.val i.isLt
        exact ⟨h1,h2,(new_element (E i.val) (S i.val)).mpr h3,h4,h5⟩)
      hlast hedge ((new_element (E l) (S l)).mpr hnew) hfull hpartial hfinish
    exact ⟨h.1,h.2.1.symm,h.2.2⟩

end Sub.S5121s43
