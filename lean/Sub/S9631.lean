import Mathlib
import Audit.A9041

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9631

open Audit.A9041
theorem solution : ¬ Audit.A9041.claim_1 := by
  classical
  intro h
  let e1 : Fin 2 → ℝ := ![1, 0]
  let e2 : Fin 2 → ℝ := ![0, 1]
  let X : Finset (Fin 2 → ℝ) := {e1, e2}
  let d : Fin 1 → ℝ := ![0]
  have hunit : ∀ x ∈ X, ∑ i, (x i)^2 = 1 := by
    intro x hx; simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [e1, e2, Fin.sum_univ_two]
  have ha : aFinset X = ({0} : Finset ℝ) := by
    ext z
    simp [aFinset, X, e1, e2, innerR, Fin.sum_univ_two]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hne⟩, hz⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [e1, e2]
    · intro hz; refine ⟨e1, e2, ?_⟩; simp [X, e1, e2, innerR, Fin.sum_univ_two]; linarith
  have hcard : (aFinset X).card = 1 := by simp [ha]
  have heq : aFinset X = Finset.univ.image d := by simp [ha, d]
  obtain ⟨M, hM, hmax, hcardM⟩ := h 2 1 1 X d hunit hcard heq
  rcases hM with ⟨a, ha_nonneg, hp, hEq⟩
  have hM0 : 0 ≤ M := by rw [hEq]; have ha0 := ha_nonneg 0; simpa using (show (0 : ℝ) ≤ 1 + a 0 by linarith)
  have hgt : M + 1 ∈ lpValues 2 1 1 d := by
    refine ⟨fun _ => M, ?_, ?_, ?_⟩
    · intro j; fin_cases j; simpa using hM0
    · intro kk; fin_cases kk; simp [gegen, d]
    · simp only [Fin.sum_univ_one] at hEq ⊢; linarith
  have hle := hmax (M + 1) hgt
  linarith

end Sub.S9631
