import Audit.A9820
import Audit.A9820s3
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10028

open Audit.A9820 Audit.A9820s3

theorem table_same : tabOne = tbl := rfl

theorem readCell (x y : Dot fig4) : (tableT x y).id = tbl x.id y.id := by
  change tabOne x.id y.id = _
  rw [table_same]

theorem solution : Audit.A9820.claim_3 ↔ Audit.A9820s3.claim_1 := by
  constructor
  · rintro ⟨hfg,hfh,hgh,hfe,hne,hl,hr,_⟩
    have x : tbl 6 7 = 6 := (readCell ⟨6⟩ ⟨7⟩).symm.trans (congrArg Dot.id hfg)
    have y : tbl 6 8 = 1 := (readCell ⟨6⟩ ⟨8⟩).symm.trans (congrArg Dot.id hfh)
    have z : tbl 7 8 = 5 := (readCell ⟨7⟩ ⟨8⟩).symm.trans (congrArg Dot.id hgh)
    have u : tbl 6 5 = 0 := (readCell ⟨6⟩ ⟨5⟩).symm.trans (congrArg Dot.id hfe)
    have nz : (1 : Fin 10) ≠ 0 := fun e => hne (dot_inj e)
    refine ⟨congrArg (fun t => tbl t 8) x, y, nz, u.symm,
      congrArg (tbl 6) z.symm, fun ha => nz ?_⟩
    calc
      (1 : Fin 10) = (tableT (tableT ⟨6⟩ ⟨7⟩) ⟨8⟩).id := congrArg Dot.id hl.symm
      _ = tbl (tbl 6 7) 8 := by rw [readCell, readCell]
      _ = tbl 6 (tbl 7 8) := ha 6 7 8
      _ = (tableT ⟨6⟩ (tableT ⟨7⟩ ⟨8⟩)).id := by rw [readCell, readCell]
      _ = 0 := congrArg Dot.id hr
  · rintro ⟨hl,hfh,hne,hfe,hr,hna⟩
    have x : tableT ⟨6⟩ ⟨7⟩ = ⟨6⟩ := rfl
    have z : tableT ⟨7⟩ ⟨8⟩ = ⟨5⟩ := rfl
    refine ⟨x,dot_inj ((readCell _ _).trans hfh),z,dot_inj ((readCell _ _).trans hfe.symm),
      fun e => hne (congrArg Dot.id e),?_,?_,?_⟩
    · apply dot_inj
      rw [readCell, readCell]
      exact hl.trans hfh
    · apply dot_inj
      rw [readCell, readCell]
      exact (hfe.trans hr).symm
    · intro ht
      apply hna
      intro i j k
      have h := congrArg Dot.id (ht.2.2.2 ⟨i⟩ ⟨j⟩ ⟨k⟩)
      rw [readCell, readCell, readCell, readCell] at h
      exact h

end Sub.S10028
