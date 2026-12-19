import Mathlib
import Audit.A7081

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7744

open Matrix Polynomial
open Audit.A7081

lemma isReg_bot (n : ℕ) : IsReg (⊥ : SimpleGraph (Fin n)) 0 := by
  intro v
  simp [deg]

theorem solution : ¬ Audit.A7081.claim_3 := by
  intro h
  have hspec := (h 2 0 (⊥ : SimpleGraph (Fin 2)) (by norm_num) (isReg_bot 2)).2 1 (⊥ : SimpleGraph (Fin 1))
  have hcard := congrArg Multiset.card hspec
  have hL : (specPoly (coronaChar (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 2)))).card = 3 := by
    rw [specPoly, ← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)]
    change (coronaAdj (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 2))).charpoly.natDegree = 3
    rw [Matrix.charpoly_natDegree_eq_dim]
    simp
  have hchar2 : charC (⊥ : SimpleGraph (Fin 2)) = Polynomial.X ^ 2 := by
    rw [charC]
    have hz : adjC (⊥ : SimpleGraph (Fin 2)) = 0 := by
      ext i j
      simp [adjC, SimpleGraph.adjMatrix_apply]
    rw [hz, Matrix.charpoly_zero]
    simp
  have hchar1 : charC (⊥ : SimpleGraph (Fin 1)) = Polynomial.X := by
    rw [charC]
    have hz : adjC (⊥ : SimpleGraph (Fin 1)) = 0 := by
      ext i j
      simp [adjC, SimpleGraph.adjMatrix_apply]
    rw [hz, Matrix.charpoly_zero]
    simp
  have hroots2 : (specPoly (charC (⊥ : SimpleGraph (Fin 2)))).filter (fun x => x ≠ (0 : ℂ)) = 0 := by
    rw [specPoly, hchar2, Polynomial.roots_pow, Polynomial.roots_X]
    simp
  have hroots1 : specPoly (charC (⊥ : SimpleGraph (Fin 1))) = {(0 : ℂ)} := by
    rw [specPoly, hchar1, Polynomial.roots_X]
  have hquad : (Polynomial.X ^ 2 + -Polynomial.C (2 : ℂ)).roots.card = 2 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)]
    compute_degree!
  have hR : (repMult 1 ((specPoly (charC (⊥ : SimpleGraph (Fin 2)))).filter (fun x => x ≠ (0 : ℂ))) +
      (specPoly (charC (⊥ : SimpleGraph (Fin 1)))).bind (fun μ =>
        (Polynomial.X ^ 2 - Polynomial.C (μ + (0 : ℂ)) * Polynomial.X +
          Polynomial.C (μ * (0 : ℂ) - (2 : ℂ))).roots)).card = 2 := by
    rw [repMult, hroots2, hroots1]
    simp [hquad]
  have h32 : (3 : ℕ) = 2 := by
    calc (3 : ℕ) = _ := hL.symm
      _ = _ := hcard
      _ = 2 := hR
  omega

end Sub.S7744
