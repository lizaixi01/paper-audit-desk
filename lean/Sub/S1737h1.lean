import Mathlib
import Audit.A1737

set_option autoImplicit false

namespace Sub.S1737h1

theorem solution : ¬ Audit.A1737.claim_1 := by
  intro hclaim
  have hsimple : Audit.A1737.simpleWorld (fun a b : Fin 3 => decide (a ≠ b)) := by
    refine ⟨?_, ?_⟩
    · intro a
      simp
    · intro a b
      by_cases hab : a = b
      · subst hab
        rfl
      · have hba : b ≠ a := fun hb => hab hb.symm
        simp [hab, hba]
  have hsubset : ∀ a b : Fin 3,
      (fun a b : Fin 3 => decide (a ≠ b)) a b = true →
      (fun a b : Fin 3 => decide (a ≠ b)) a b = true := by
    intro a b hab
    exact hab
  have hprob : ∀ a b : Fin 3,
      (fun a b : Fin 3 => decide (a ≠ b)) a b = true →
      0 < (fun _ _ => (1 : ℝ) / 2) a b ∧
      (fun _ _ => (1 : ℝ) / 2) a b ≤ 1 ∧
      (fun _ _ => (1 : ℝ) / 2) a b = (fun _ _ => (1 : ℝ) / 2) b a ∧
      ((fun _ _ => (1 : ℝ) / 2) a b = 1 →
        (fun a b : Fin 3 => decide (a ≠ b)) a b = true) := by
    intro a b _
    show 0 < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 ≤ 1 ∧ (1 : ℝ) / 2 = (1 : ℝ) / 2 ∧
      ((1 : ℝ) / 2 = 1 → (fun a b : Fin 3 => decide (a ≠ b)) a b = true)
    refine ⟨by norm_num, by norm_num, rfl, ?_⟩
    intro hb
    norm_num at hb
  have h01 : (fun a b : Fin 3 => decide (a ≠ b)) 0 1 = true := by decide
  have h12 : (fun a b : Fin 3 => decide (a ≠ b)) 1 2 = true := by decide
  have hiff := hclaim 3
    (fun a b : Fin 3 => decide (a ≠ b))
    (fun a b : Fin 3 => decide (a ≠ b))
    (fun _ _ => (1 : ℝ) / 2)
    hsimple hsimple hsubset hprob 0 1 1 2 h01 h12
  have hc0 : Audit.A1737.commonCount
      (Audit.A1737.flipEdge (fun a b : Fin 3 => decide (a ≠ b)) 0 1) 1 2 = 0 := by
    decide
  have hc1 : Audit.A1737.commonCount
      (fun a b : Fin 3 => decide (a ≠ b)) 1 2 = 1 := by
    decide
  have hne : Audit.A1737.edgeDiscrepancy
        (fun a b : Fin 3 => decide (a ≠ b))
        (Audit.A1737.flipEdge (fun a b : Fin 3 => decide (a ≠ b)) 0 1)
        (fun _ _ => (1 : ℝ) / 2) 1 2 ≠
      Audit.A1737.edgeDiscrepancy
        (fun a b : Fin 3 => decide (a ≠ b))
        (fun a b : Fin 3 => decide (a ≠ b))
        (fun _ _ => (1 : ℝ) / 2) 1 2 := by
    intro heq
    unfold Audit.A1737.edgeDiscrepancy at heq
    rw [hc0, hc1] at heq
    simp only [Nat.cast_zero, Nat.cast_one] at heq
    have h01real : (0 : ℝ) = 1 := by linarith
    norm_num at h01real
  have hp := hiff.mp hne
  unfold Audit.A1737.printedInfluenced at hp
  obtain ⟨w, _, _, _, hor⟩ := hp
  cases hor with
  | inl hh => exact absurd hh.1 (by decide)
  | inr hh => exact absurd hh.2 (by decide)

end Sub.S1737h1
