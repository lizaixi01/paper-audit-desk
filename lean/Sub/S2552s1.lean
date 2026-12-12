import Mathlib
import Audit.A2552
import Audit.A2552s1

set_option autoImplicit false

namespace Sub.S2552s1

theorem solution : Audit.A2552.claim_1 ↔ Audit.A2552s1.claim_1 := by
  classical
  have heig : ∀ (a b : ℕ) (M : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ) (lam : ℝ),
      (∃ v : Fin a ⊕ Fin b → ℝ, v ≠ 0 ∧ M.mulVec v = lam • v) ↔
      Module.End.HasEigenvalue M.mulVecLin lam := by
    intro a b M lam
    constructor
    · intro hv
      rcases hv with ⟨v, hvne, hvEq⟩
      show Module.End.eigenspace M.mulVecLin lam ≠ ⊥
      intro hbot
      have hmem : v ∈ Module.End.eigenspace M.mulVecLin lam := by
        apply Module.End.mem_eigenspace_iff.mpr
        simpa using hvEq
      rw [hbot] at hmem
      have hv0 : v = 0 := by simpa using hmem
      exact hvne hv0
    · intro hEigen
      have hne : Module.End.eigenspace M.mulVecLin lam ≠ ⊥ := hEigen
      by_contra hcon
      apply hne
      apply le_antisymm
      · intro x hx
        have hxEqLin : M.mulVecLin x = lam • x := Module.End.mem_eigenspace_iff.mp hx
        have hxEq : M.mulVec x = lam • x := by simpa using hxEqLin
        by_cases hx0 : x = 0
        · simpa using hx0
        · exfalso
          exact hcon ⟨x, hx0, hxEq⟩
      · exact bot_le
  have hmat : ∀ c d : ℕ, Audit.A2552s1.completeBiregularAdjMatrix c d = Audit.A2552.bipAdj d c := by
    intro c d
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> rfl
  constructor
  · intro hA
    have hA' : ∀ m n : ℕ, ∀ lam : ℝ, Audit.A2552.hasEigenvalue (Audit.A2552.bipAdj m n) lam → lam ≠ Real.sqrt ((m : ℝ) * (n : ℝ)) → lam ≠ -Real.sqrt ((m : ℝ) * (n : ℝ)) → lam = 0 := hA
    show ∀ (c d : ℕ) (lam : ℝ), Module.End.HasEigenvalue (Audit.A2552s1.completeBiregularAdjMatrix c d).mulVecLin lam → lam ≠ Real.sqrt ((c : ℝ) * (d : ℝ)) → lam ≠ -Real.sqrt ((c : ℝ) * (d : ℝ)) → lam = 0
    intro c d lam hEigen hpos hneg
    have hpos' : lam ≠ Real.sqrt ((d : ℝ) * (c : ℝ)) := by
      rw [mul_comm (d : ℝ) (c : ℝ)]
      exact hpos
    have hneg' : lam ≠ -Real.sqrt ((d : ℝ) * (c : ℝ)) := by
      rw [mul_comm (d : ℝ) (c : ℝ)]
      exact hneg
    rw [hmat c d] at hEigen
    have heigA : Audit.A2552.hasEigenvalue (Audit.A2552.bipAdj d c) lam := (heig d c _ lam).mpr hEigen
    exact hA' d c lam heigA hpos' hneg'
  · intro hS
    have hS' : ∀ (c d : ℕ) (lam : ℝ), Module.End.HasEigenvalue (Audit.A2552s1.completeBiregularAdjMatrix c d).mulVecLin lam → lam ≠ Real.sqrt ((c : ℝ) * (d : ℝ)) → lam ≠ -Real.sqrt ((c : ℝ) * (d : ℝ)) → lam = 0 := hS
    show ∀ m n : ℕ, ∀ lam : ℝ, Audit.A2552.hasEigenvalue (Audit.A2552.bipAdj m n) lam → lam ≠ Real.sqrt ((m : ℝ) * (n : ℝ)) → lam ≠ -Real.sqrt ((m : ℝ) * (n : ℝ)) → lam = 0
    intro m n lam hEigen hpos hneg
    have hpos' : lam ≠ Real.sqrt ((n : ℝ) * (m : ℝ)) := by
      rw [mul_comm (n : ℝ) (m : ℝ)]
      exact hpos
    have hneg' : lam ≠ -Real.sqrt ((n : ℝ) * (m : ℝ)) := by
      rw [mul_comm (n : ℝ) (m : ℝ)]
      exact hneg
    have hEigenS : Module.End.HasEigenvalue (Audit.A2552s1.completeBiregularAdjMatrix n m).mulVecLin lam := by
      rw [hmat n m]
      exact (heig m n _ lam).mp hEigen
    exact hS' n m lam hEigenS hpos' hneg'

end Sub.S2552s1
