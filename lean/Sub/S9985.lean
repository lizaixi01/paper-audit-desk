import Audit.A3307
import Audit.A3307s44
import Mathlib.Order.Filter.Cofinite

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9985

open Filter Audit.A3307 Audit.A3307s44

theorem freeCriterion {α : Type} (u : Ultrafilter α) :
    noAtom u ↔ ∀ a, u ≠ pure a := by
  constructor
  · rintro hu a rfl
    have hm : ({a} : Set α)ᶜ ∈ (pure a : Ultrafilter α) :=
      hu (Set.finite_singleton a).compl_mem_cofinite
    exact (Ultrafilter.mem_pure.mp hm) (Set.mem_singleton a)
  · intro h
    rcases u.le_cofinite_or_eq_pure with hc | ⟨a,he⟩
    · exact hc
    · exact (h a he).elim

theorem freeFilter {α : Type} (u : Ultrafilter α) :
    noAtom u ↔ ∀ a, (u : Filter α) ≠ pure a := by
  rw [freeCriterion]
  constructor
  · intro h a he
    exact h a (Ultrafilter.coe_injective (show (u : Filter α) = ((pure a : Ultrafilter α) : Filter α) from he))
  · rintro h a rfl
    exact h a rfl

theorem twoWindows {G : Type} [Group G] (F : Window G) :
    twoWin F ↔ twoSidedFolner F := by
  classical
  simp only [twoWin, twoSidedFolner, stableShifts, gapSet, relativeSymmetricDifference,
    Finset.union_comm]

theorem solution : Audit.A3307.claim_44 ↔ Audit.A3307s44.claim_1 := by
  constructor
  · rintro h G inst cnt A ⟨F,p,d,r,hF,hp,hr,hd,hl⟩
    exact h G A ⟨F, (twoWindows F).mpr hF, p,d,r,(freeFilter p).mpr hp,hd,hl,hr⟩
  · rintro h G inst cnt A ⟨F,hF,p,d,r,hp,hd,hl,hr⟩
    exact h G A ⟨F,p,d,r,(twoWindows F).mp hF,(freeFilter p).mp hp,hr,hd,hl⟩

end Sub.S9985
