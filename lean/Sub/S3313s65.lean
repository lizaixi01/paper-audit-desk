import Mathlib
import Audit.A3313
import Audit.A3313s65

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3313s65

theorem solution : Audit.A3313.claim_65 ↔ Audit.A3313s65.claim_1 := by
  constructor
  · intro h65 D _hpre
    have hg : ∀ i, Audit.A3313.sgGraph ((fun _ : Fin 1 => (0 : Matrix (Fin 1) (Fin 1) ℝ)) i) := by
      intro i
      simp [Audit.A3313.sgGraph, Audit.A3313.sgEntry, Audit.A3313.sgSign]
    have hreg : ∀ i, Audit.A3313.sgRegular ((fun _ : Fin 1 => (0 : Matrix (Fin 1) (Fin 1) ℝ)) i) ((fun _ : Fin 1 => 0) i) := by
      intro i
      simp [Audit.A3313.sgRegular, Audit.A3313.sgDeg]
    have hspec := h65 (Fin 1) (fun _ => Fin 1) (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => 0) hg hreg
    have hL : Audit.A3313.sgSize (Audit.A3313.sgCP (fun _ : Fin 1 => (0 : Matrix (Fin 1) (Fin 1) ℝ))) = 0 := by
      simp [Audit.A3313.sgSize, Audit.A3313.sgDeg, Audit.A3313.sgCP]
    have hR : (1 / 2 : ℝ) * 2 * ((∑ i : Fin 1, ((0 : ℕ) : ℝ)) - 1) * ((Fintype.card (∀ i : Fin 1, Fin 1) : ℕ) : ℝ) = -1 := by
      norm_num [Fintype.card_pi, Fin.sum_univ_one]
    have hint_real : (0 : ℝ) = -1 := hL.symm.trans (hspec.1.trans hR)
    have key : ∀ x y : ℝ, x = y := by
      intro x y
      linear_combination (x - y) * hint_real
    refine ⟨?_, ?_⟩
    · have hr : ((D.m : ℤ) : ℝ) = (((2 * (D.k - 1) * D.n) / 2 : ℤ) : ℝ) := key _ _
      exact_mod_cast hr
    · have hr : (((D.m - D.n : ℤ)) : ℝ) = (((D.k - 2) * D.n : ℤ) : ℝ) := key _ _
      exact_mod_cast hr
  · intro h1 I _inst1 _inst2 _inst3 X _inst4 _inst5 _inst6 P d _hg _hreg
    have hD := h1 ⟨1, 0, 0, 0, -2⟩ ⟨rfl, by decide⟩
    have hint_int : (0 : ℤ) = -1 := hD.1.trans (by decide)
    have hint_real : (0 : ℝ) = -1 := by exact_mod_cast hint_int
    have key : ∀ x y : ℝ, x = y := by
      intro x y
      linear_combination (x - y) * hint_real
    refine ⟨?_, ?_⟩
    · exact key _ _
    · exact key _ _

end Sub.S3313s65
