import Mathlib
import Audit.A1727

set_option autoImplicit false

namespace Sub.S1727h1

theorem solution : ¬ Audit.A1727.claim_1 := by
  intro hclaim
  have hadj : Audit.A1727.simpleAdj (fun u v : Fin 2 => decide (u.val ≠ v.val)) := by
    refine ⟨?_, ?_⟩
    · intro u
      simp
    · intro u v
      fin_cases u <;> fin_cases v <;> rfl
  have hclique : Audit.A1727.cliqueOrder (fun u v : Fin 2 => decide (u.val ≠ v.val)) 2 := by
    refine ⟨?_, ?_⟩
    · refine ⟨Finset.univ, ?_, by simp⟩
      intro u _ v _ huv
      have hval : u.val ≠ v.val := by
        intro hv
        exact huv (Fin.ext hv)
      simp [hval]
    · intro vertices _
      calc vertices.card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ vertices)
        _ = 2 := by simp
  have hsimplex : Audit.A1727.simplex (fun u : Fin 2 => if u.val = 0 then (2 : ℝ) / 3 else 1 / 3) := by
    refine ⟨?_, ?_⟩
    · intro u
      fin_cases u <;> norm_num
    · simp only [Fin.sum_univ_two]
      norm_num
  have hiff := hclaim 2 (fun u v : Fin 2 => decide (u.val ≠ v.val)) 2 (fun u : Fin 2 => if u.val = 0 then (2 : ℝ) / 3 else 1 / 3) hadj hclique hsimplex
  have hcomplete : Audit.A1727.completeParts (fun u v : Fin 2 => decide (u.val ≠ v.val)) (fun u : Fin 2 => if u.val = 0 then (2 : ℝ) / 3 else 1 / 3) 2 := by
    refine ⟨fun u => u.val, ?_, ?_⟩
    · intro y
      refine ⟨⟨y, ?_⟩, rfl⟩
      fin_cases y <;> norm_num
    · intro u v
      constructor
      · intro h
        have hne : u.val.val ≠ v.val.val := of_decide_eq_true h
        intro heq
        exact hne (congrArg Fin.val heq)
      · intro h
        have hne : u.val.val ≠ v.val.val := by
          intro hv
          exact h (Fin.ext hv)
        simp [hne]
  have hnot : ¬ Audit.A1727.graphForm (fun u v : Fin 2 => decide (u.val ≠ v.val)) (fun u : Fin 2 => if u.val = 0 then (2 : ℝ) / 3 else 1 / 3) = 1 - 1 / ((2 : Nat) : ℝ) := by
    intro heq
    norm_num [Audit.A1727.graphForm, Fin.sum_univ_two] at heq
  exact hnot (hiff.mpr hcomplete)

end Sub.S1727h1
