import Mathlib
import Audit.A5582

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9412

open Audit.A5582

def d5582 : CoorientedFrontDiagram where
  Crossing := Unit
  Arc := Bool
  Region := Bool
  sideRegion := fun _ s => s
  coorient := fun a => a
  isClosed := fun _ => False
  spokeArc := fun _ i => decide (2 ≤ i.val)
  spokeOut := fun _ i => decide (i.val % 2 = 1)
  sectorRegion := fun _ i => decide (i.val % 2 = 0)
  closed_not_spoke := by
    intro a ha
    exact ha.elim
  open_two_ends := by
    intro a _
    cases a with
    | false =>
      refine ⟨(), 0, (), 1, Or.inr (by decide), rfl, rfl, ?_⟩
      intro c i hi
      fin_cases i <;> simp_all
    | true =>
      refine ⟨(), 2, (), 3, Or.inr (by decide), rfl, rfl, ?_⟩
      intro c i hi
      fin_cases i <;> simp_all
  sector_on_left_of_out := by
    intro c i
    fin_cases i <;> rfl
  sector_on_right_of_next := by
    intro c i
    fin_cases i <;> rfl
  region_surjective := by
    intro r
    exact ⟨false, r, rfl⟩
  open_arc_out_opposite := by
    intro a c₁ i₁ c₂ i₂ _ h₁ h₂ hne
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  strand_coorient_through := by
    intro c i
    fin_cases i <;> decide

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  obtain ⟨-, h2⟩ := h d5582
  have hone : IsOneComponent d5582 := by
    refine Or.inr ⟨fun a ha => ha, ?_⟩
    intro a₁ a₂
    cases a₁ <;> cases a₂
    · exact Relation.EqvGen.refl false
    · refine Relation.EqvGen.rel false true (Or.inl ?_)
      exact ⟨(), 0, rfl, rfl⟩
    · refine Relation.EqvGen.rel true false (Or.inr ?_)
      exact ⟨(), 0, rfl, rfl⟩
    · exact Relation.EqvGen.refl true
  have halt : SuccessiveCrossingStrandsAlternate d5582 := by
    intro w hw k
    have hstep := hw k
    have key : ∀ i j : Fin 4, IsOppositeSpoke d5582 () (i + 2) () j →
        (crossingStrandRel d5582 () i ↔ ¬ crossingStrandRel d5582 () j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [IsOppositeSpoke, crossingStrandRel, coorientInto, d5582]
    have hc1 : (w.2 k.castSucc).1 = () := rfl
    have hc2 : (w.2 k.succ).1 = () := rfl
    rw [hc1, hc2] at hstep ⊢
    exact key _ _ hstep
  obtain ⟨lab, hlab⟩ := h2 hone halt
  have hshare : sharesBorder d5582 false true := ⟨false, false, rfl, rfl⟩
  cases hl0 : lab false <;> cases hl1 : lab true
  · have hb := hlab.1 false hl0 true false rfl
    exact Bool.noConfusion hb
  · have hb := hlab.1 false hl0 true false rfl
    exact Bool.noConfusion hb
  · have hb := hlab.1 false hl0 true false rfl
    exact Bool.noConfusion hb
  · have hw := hlab.2.1 false hl0 false false rfl
    exact hw rfl
  · have hw := hlab.2.1 false hl0 false false rfl
    exact hw rfl
  · have hw := hlab.2.1 false hl0 false false rfl
    exact hw rfl
  · have hb := hlab.1 true hl1 false true rfl
    exact Bool.noConfusion hb
  · have hw := hlab.2.1 true hl1 true true rfl
    exact hw rfl
  · exact hlab.2.2.2.2 false true hl0 hl1 (fun h => Bool.noConfusion h) hshare

end Sub.S9412
