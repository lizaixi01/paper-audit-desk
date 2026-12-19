import Mathlib
import Audit.A3528
import Audit.A3528s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3528s4

set_option maxHeartbeats 100000 in
theorem eigen_bridge {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' M) μ ↔ ∃ v : Fin n → ℝ, v ≠ 0 ∧ M.mulVec v = μ • v := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    obtain ⟨hm,hn⟩ := Module.End.hasEigenvector_iff.mp hv
    exact ⟨v,hn,Module.End.mem_eigenspace_iff.mp hm⟩
  · rintro ⟨v,hn,hm⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hm,hn⟩)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3528.claim_4 ↔ Audit.A3528s4.claim_1 := by
  unfold Audit.A3528.claim_4 Audit.A3528s4.claim_1 Audit.A3528.IsPermutationMatrix
  constructor
  · intro h n M ha hb hc hd he
    exact h n M ha hb hc hd (fun μ hμ => he μ ((eigen_bridge M μ).mp hμ))
  · intro h n M ha hb hc hd he
    exact h n M ha hb hc hd (fun μ hμ => he μ ((eigen_bridge M μ).mpr hμ))

end Sub.S3528s4
