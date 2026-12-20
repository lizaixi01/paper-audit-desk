import Mathlib
import Audit.A5463
import Audit.A5463s40

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5463s40

-- Structural revalidation and bounded arithmetic normalization of Sub.S8463 by ysuny1172.
open Audit.A5463
open Audit.A5463s40 (yesRows)

def splitColumns (A B C : Set (Fin 7)) :=
  (¬ A ⊆ C) ∧ (¬ C ⊆ A) ∧ (¬ B ⊆ C) ∧ (¬ C ⊆ B) ∧ (¬ A ⊆ B) ∧ (¬ B ⊆ A)

theorem directed (D : Fin 3 → Set (Fin 7)) : splitColumns (D 0) (D 1) (D 2) ↔
    ∀ i j, i ≠ j → ∃ x, x ∈ D i ∧ x ∉ D j := by
  constructor
  · rintro ⟨a,b,c,d,e,f⟩ i j ne
    apply Set.not_subset.mp
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | assumption
  intro h
  exact ⟨Set.not_subset.mpr (h 0 2 (by norm_num)),Set.not_subset.mpr (h 2 0 (by norm_num)),
    Set.not_subset.mpr (h 1 2 (by norm_num)),Set.not_subset.mpr (h 2 1 (by norm_num)),
    Set.not_subset.mpr (h 0 1 (by norm_num)),Set.not_subset.mpr (h 1 0 (by norm_num))⟩

theorem readRows (i : Fin 7) :
    (i ∈ wineFset wineG ↔ i ∈ yesRows 0) ∧
    (i ∈ wineKset wineG ↔ i ∈ yesRows 1) ∧
    (i ∈ wineNset wineG ↔ i ∈ yesRows 2) := by
  have h := wineCorrect wineG wineDel i
  rw [wineKeepDel,wineGdel] at h
  refine ⟨h.1.trans ?_,h.2.1.trans ?_,h.2.2.trans ?_⟩ <;> fin_cases i <;> simp [yesRows,wineExpectG,Set.mem_insert_iff,Set.mem_singleton_iff] <;> norm_num

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5463.claim_40 ↔ Audit.A5463s40.claim_1 := by
  have e : wineFset wineG=yesRows 0 := Set.ext fun i => (readRows i).1
  have u : wineKset wineG=yesRows 1 := Set.ext fun i => (readRows i).2.1
  have w : wineNset wineG=yesRows 2 := Set.ext fun i => (readRows i).2.2
  change splitColumns (wineFset wineG) (wineKset wineG) (wineNset wineG) ↔ _
  rw [e,u,w]
  exact directed yesRows

end Sub.S5463s40
