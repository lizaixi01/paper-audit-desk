import Mathlib
import Audit.A1682

set_option autoImplicit false

namespace Sub.S1682h3

theorem solution : ¬ Audit.A1682.claim_3 := by
  intro h
  have hspec := h 1 le_rfl ⊥ ∅
  dsimp only at hspec
  obtain ⟨h1, _⟩ := hspec
  have htop : ∀ S : Set (Matrix (Fin 1) (Fin 1) ℝ), Algebra.adjoin ℝ S = ⊤ := by
    intro S
    ext M
    constructor
    · intro _
      simp
    · intro _
      have hmem : algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) (M 0 0) ∈ Algebra.adjoin ℝ S :=
        Subalgebra.algebraMap_mem _ _
      have heq : algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) (M 0 0) = M := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]
      rw [heq] at hmem
      exact hmem
  have hcont : ¬ Audit.A1682.isControllablePair (⊥ : SimpleGraph (Fin 1)) ∅ := by
    intro hc
    have hc' : (Audit.A1682.walkMat ((⊥ : SimpleGraph (Fin 1)).adjMatrix ℝ) (Audit.A1682.charVec ∅)).det ≠ 0 := hc
    have hy : Audit.A1682.charVec (∅ : Finset (Fin 1)) = 0 := by
      ext i
      simp [Audit.A1682.charVec]
    have hw : Audit.A1682.walkMat ((⊥ : SimpleGraph (Fin 1)).adjMatrix ℝ) (Audit.A1682.charVec ∅) = 0 := by
      ext i j
      simp [Audit.A1682.walkMat, hy]
    rw [hw] at hc'
    simp at hc'
  exact hcont (h1.mpr (htop _))

end Sub.S1682h3
