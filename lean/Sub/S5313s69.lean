import Mathlib
import Audit.A5313
import Audit.A5313s69

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5313s69

-- Revalidation of the structural proof in Sub.S8442 originally submitted by ysuny1172.
open Audit.A5313
open Audit.A5313s69 (fromExample fromImplication reichenbach)

theorem inverseVal (x : U) :
    (selectN (NI rm42_IRC) x).val=fromImplication x.val := by
  by_cases e : x=0
  · subst x
    simp [selectN,fromImplication]
  have w : x.val ≠ 0 := fun h => e (Subtype.ext h)
  let W := {t : U | x < NI rm42_IRC t}
  let Z := insert (0:ℝ) {t ∈ Set.Icc (0:ℝ) 1 | x.val < reichenbach t 0}
  have ne : Z.Nonempty := ⟨0,Set.mem_insert _ _⟩
  have hi : ∀ t ∈ Z, t ≤ (1:ℝ) := by
    rintro t (rfl|⟨h,_⟩)
    · exact zero_le_one
    exact h.2
  have lo : (0:ℝ) ≤ sSup Z := le_csSup ⟨1,hi⟩ (Set.mem_insert _ _)
  let u : U := ⟨sSup Z,lo,csSup_le ne hi⟩
  rw [selectN,ite_eq_right e,fromImplication,ite_eq_right w]
  change (sSup W).val = sSup Z
  apply le_antisymm
  · change sSup W ≤ u
    exact sSup_le fun t a => show t.val ≤ sSup Z from
      le_csSup ⟨1,hi⟩ (Or.inr ⟨t.property,a⟩)
  apply csSup_le ne
  rintro t (rfl|⟨g,a⟩)
  · exact (sSup W).property.1
  exact show (⟨t,g⟩ : U) ≤ sSup W from le_sSup a

theorem exampleVal (x : U) : (rm42_aleph x).val=fromExample x.val := by
  by_cases e : x=0
  · subst x
    simp [rm42_aleph,fromExample]
  have w : x.val ≠ 0 := fun h => e (Subtype.ext h)
  rw [rm42_aleph,ite_eq_right e,fromExample,ite_eq_right w]

theorem transfer (x y : U) :
    recoverD rm42_IRC x y=rm42_D x y ↔
    reichenbach (fromImplication x.val) y.val=reichenbach (fromExample x.val) y.val := by
  rw [←inverseVal,←exampleVal,Subtype.ext_iff]
  rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5313.claim_69 ↔ Audit.A5313s69.claim_1 := by
  constructor
  · intro e x hx y hy
    exact (transfer ⟨x,hx⟩ ⟨y,hy⟩).mp (congrFun (congrFun e _) _)
  intro e
  exact funext fun x => funext fun y => (transfer x y).mpr (e _ x.property _ y.property)

end Sub.S5313s69
