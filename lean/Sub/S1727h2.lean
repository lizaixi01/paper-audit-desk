import Mathlib
import Audit.A1727

set_option autoImplicit false

namespace Sub.S1727h2

theorem solution : ¬ Audit.A1727.claim_2 := by
  intro h
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hsimple : Audit.A1727.simpleAdj (fun (u : Fin 2) (v : Fin 2) => decide (u ≠ v)) := by
    refine ⟨?_, ?_⟩
    · intro u
      simp
    · intro u v
      by_cases huv : u = v
      · simp [huv]
      · have hv : v ≠ u := fun hvp => huv hvp.symm
        simp [huv, hv]
  have hclique : Audit.A1727.cliqueOrder (fun (u : Fin 2) (v : Fin 2) => decide (u ≠ v)) 2 := by
    refine ⟨?_, ?_⟩
    · refine ⟨Finset.univ, ?_, by simp⟩
      intro u _ v _ huv
      simp [huv]
    · intro vertices _
      have hv := Finset.card_le_univ vertices
      simpa using hv
  have hlocal : Audit.A1727.localCliqueOrder (fun (u : Fin 2) (v : Fin 2) => decide (u ≠ v)) (fun (_ : Fin 2) (_ : Fin 2) => 2) := by
    intro u v _
    refine ⟨?_, ?_⟩
    · refine ⟨Finset.univ, ?_, Finset.mem_univ u, Finset.mem_univ v, by simp⟩
      intro a _ b _ hab
      simp [hab]
    · intro vertices _ _ _
      have hv := Finset.card_le_univ vertices
      simpa using hv
  have hsimplex : Audit.A1727.simplex (fun (u : Fin 2) => if u = 0 then (1 / 4 : ℝ) else 3 / 4) := by
    refine ⟨?_, ?_⟩
    · intro u
      show (0 : ℝ) ≤ (if u = 0 then (1 / 4 : ℝ) else 3 / 4)
      split_ifs <;> norm_num
    · simp only [Fin.sum_univ_two]
      norm_num [h10]
  have hcomp : Audit.A1727.completeParts (fun (u : Fin 2) (v : Fin 2) => decide (u ≠ v)) (fun (u : Fin 2) => if u = 0 then (1 / 4 : ℝ) else 3 / 4) 2 := by
    refine ⟨fun (u : {u : Fin 2 // (fun (w : Fin 2) => if w = 0 then (1 / 4 : ℝ) else 3 / 4) u ≠ 0}) => u.1, ?_, ?_⟩
    · intro y
      refine ⟨⟨y, ?_⟩, rfl⟩
      show (if y = 0 then (1 / 4 : ℝ) else 3 / 4) ≠ 0
      split_ifs <;> norm_num
    · intro u v
      show (decide (u.1 ≠ v.1) = true) ↔ u.1 ≠ v.1
      simp
  have hval : Audit.A1727.weightedGraphForm (fun (u : Fin 2) (v : Fin 2) => decide (u ≠ v)) (fun (_ : Fin 2) (_ : Fin 2) => 2) (fun (u : Fin 2) => if u = 0 then (1 / 4 : ℝ) else 3 / 4) = 3 / 4 := by
    unfold Audit.A1727.weightedGraphForm
    simp only [Fin.sum_univ_two]
    norm_num [h01, h10]
  obtain ⟨h_le, h_eq⟩ := h 2 (fun (u : Fin 2) (v : Fin 2) => decide (u ≠ v)) 2 (fun (_ : Fin 2) (_ : Fin 2) => 2) (fun (u : Fin 2) => if u = 0 then (1 / 4 : ℝ) else 3 / 4) hsimple hclique (by norm_num) hlocal hsimplex
  have hone := h_eq.mpr hcomp
  rw [hval] at hone
  norm_num at hone

end Sub.S1727h2
