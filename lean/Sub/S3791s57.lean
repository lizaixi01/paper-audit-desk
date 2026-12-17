import Mathlib
import Audit.A3791
import Audit.A3791s57

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3791s57

open Finset
open scoped Classical

private theorem certified_agrees {F J : Type} [Field F] [Fintype J] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (B : Fin k ↪ J) (n r d : ℕ) :
    (Fintype.card J = n ∧ Function.Injective C ∧ Audit.A3791.isCode C d ∧ Audit.A3791.exactDist C d ∧
      Audit.A3791.systematicInfo C B r) ↔ Audit.A3791s57.certified C B n r d := by
  have spanRange : (C '' (↑(univ : Finset J) : Set J)) = Set.range C := by
    rw [Finset.coe_univ, Set.image_univ]
  constructor
  · intro h
    obtain ⟨hn, hinj, ⟨hk,hd,hspan,hlo⟩, hdist, hsys, hlocal⟩ := h
    obtain ⟨x, hx, hwt⟩ := hdist.2
    unfold Audit.A3791.rk Audit.A3791.space at hspan
    rw [spanRange] at hspan
    exact ⟨hn, hinj, hk, hd, hspan, hlo, ⟨x,hx,hwt.symm⟩, hlocal, hsys⟩
  · intro h
    obtain ⟨hn, hinj, hk, hd, hspan, hlo, ⟨x,hx,hwt⟩, hlocal, hsys⟩ := h
    rw [← spanRange] at hspan
    exact ⟨hn, hinj, ⟨hk,hd,hspan,hlo⟩, ⟨hlo,x,hx,hwt.symm⟩, hsys, hlocal⟩

private theorem support_cover {F J : Type} [Field F] [Fintype J] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (L : Finset J) :
    (L.biUnion fun i => Audit.A3791.nz (C i)) = univ ↔
      ∀ m, ∃ i ∈ L, C i m ≠ 0 := by
  constructor
  · intro h m
    have hm : m ∈ L.biUnion (fun i => Audit.A3791.nz (C i)) := by
      rw [h]
      exact Finset.mem_univ m
    obtain ⟨i, hi, hnz⟩ := Finset.mem_biUnion.mp hm
    exact ⟨i,hi,(Finset.mem_filter.mp hnz).2⟩
  · intro h
    apply Finset.eq_univ_of_forall
    intro m
    obtain ⟨i,hi,hnz⟩ := h m
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ m,hnz⟩⟩

private theorem supports_agree {F J : Type} [Field F] [Fintype J] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (B : Fin k ↪ J) (r d : ℕ) :
    Audit.A3791.canonical C B r d ↔ Audit.A3791s57.paritySupports C B r d := by
  constructor
  · intro h
    obtain ⟨hs,L,H,⟨hIL,hIH,hLH,hall⟩,hl,hh,hweights,hpairwise,hcover,hheavy⟩ := h
    exact ⟨L,H,hl,hh,hall,hIL,hIH,hLH,hweights,
      (fun i hi j hj hij => hpairwise hi hj hij),(support_cover C L).mp hcover,hheavy,hs⟩
  · intro h
    obtain ⟨L,H,hl,hh,hall,hIL,hIH,hLH,hweights,hpairwise,hcover,hheavy,hs⟩ := h
    exact ⟨hs,L,H,⟨hIL,hIH,hLH,hall⟩,hl,hh,hweights,
      (fun i hi j hj hij => hpairwise i hi j hj hij),(support_cover C L).mpr hcover,hheavy⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3791.claim_57 ↔ Audit.A3791s57.claim_1 := by
  unfold Audit.A3791.claim_57 Audit.A3791s57.claim_1
  constructor
  · intro first k r d n hdiv hr hlt hd hsize hex hall
    apply first n k r d ⟨hr,hdiv,hlt,hsize⟩ hd
    · obtain ⟨F, fF, finF, J, finJ, decJ, C, B, h⟩ := hex
      obtain ⟨hn, hinj, hcode, hdist, hsys⟩ := (certified_agrees C B n r d).mpr h
      exact ⟨F,fF,finF,J,finJ,decJ,hn,C,B, hinj, hcode,hdist,hsys⟩
    · intro F _ _ J _ _ hn C B hinj hcode hdist hsys
      apply (supports_agree C B r d).mpr
      exact hall F J C B ((certified_agrees C B n r d).mp ⟨hn, hinj, hcode,hdist,hsys⟩)
  · intro second n k r d ⟨hr,hdiv,hlt,hsize⟩ hd hex hall
    apply second k r d n hdiv hr hlt hd hsize
    · obtain ⟨F,fF,finF,J,finJ,decJ,hn,C,B, hinj, hcode,hdist,hsys⟩ := hex
      exact ⟨F,fF,finF,J,finJ,decJ,C,B,(certified_agrees C B n r d).mp ⟨hn, hinj, hcode,hdist,hsys⟩⟩
    · intro F _ _ J _ _ C B h
      obtain ⟨hn, hinj, hcode, hdist, hsys⟩ := (certified_agrees C B n r d).mpr h
      exact (supports_agree C B r d).mp (hall F J hn C B hinj hcode hdist hsys)

end Sub.S3791s57
