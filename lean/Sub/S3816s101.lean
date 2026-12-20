import Mathlib
import Audit.A3816
import Audit.A3816s101

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s101

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3816.claim_101 ↔ Audit.A3816s101.claim_1 := by
  have hs (n : ℕ) (A : Fin n → Fin n → Fin n → ℚ) :
      Audit.A3816.hlLargestPrintedSingularValues A=
      {s | Audit.A3816s101.singularValue (fun i j k => (A i j k:ℝ)) s} := by
    ext s
    simp only [Audit.A3816.hlLargestPrintedSingularValues,Audit.A3816.hlPrintedSingularValue,
      Audit.A3816.hlPrintedSingularVectors,Audit.A3816s101.singularValue,Set.mem_setOf_eq,pow_one]
  unfold Audit.A3816.claim_101 Audit.A3816.hlPrintedOptimalCoefficientsAreSpectralExtrema Audit.A3816s101.claim_1
  simp only [hs]
  constructor
  · intro h n hn A ha
    rcases h n hn A ha with ⟨s,t,hsp,htp,hsing,heig,heq,hnorm,rest⟩
    subst t
    exact ⟨s,hsp,hsing,heig,hnorm,rest⟩
  · intro h n hn A ha
    rcases h n hn A ha with ⟨s,hsp,hsing,heig,hnorm,rest⟩
    exact ⟨s,s,hsp,hsp,hsing,heig,rfl,hnorm,rest⟩

end Sub.S3816s101
