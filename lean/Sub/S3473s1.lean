import Audit.A3473
import Audit.A3473s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3473s1

theorem kernel_eq {F : Type} [Field F] {s : ℕ}
    (Q : QuadraticForm F (Fin s → F)) :
    Audit.A3473.quadKernel Q = Q.polarBilin.ker := by
  ext x
  rw [LinearMap.mem_ker]
  change (∀ z, Q (x + z) - Q x - Q z = 0) ↔ Q.polarBilin x = 0
  constructor
  · intro h
    apply LinearMap.ext
    intro z
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, LinearMap.zero_apply]
    exact h z
  · intro h z
    rw [← QuadraticMap.polar, ← QuadraticMap.polarBilin_apply_apply, h, LinearMap.zero_apply]

theorem rank_eq {F : Type} [Field F] {s : ℕ} (Q : QuadraticForm F (Fin s → F)) :
    Audit.A3473.quadRank Q = Audit.A3473s1.rank Q := by
  unfold Audit.A3473.quadRank Audit.A3473s1.rank
  rw [kernel_eq]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3473.claim_1 ↔ Audit.A3473s1.claim_1 := by
  unfold Audit.A3473.claim_1 Audit.A3473s1.claim_1
  constructor
  · intro h p e s _ hp he hs h3 F _ _ _ _ hF Q r T d hr hdiag hcount
    exact h p e s hp he hs h3 F hF Q r T d ((rank_eq Q).trans hr) hdiag hcount
  · intro h p e s _ hp he hs h3 F _ _ _ _ hF Q r T d hr hdiag hcount
    exact h p e s hp he hs h3 F hF Q r T d ((rank_eq Q).symm.trans hr) hdiag hcount

end Sub.S3473s1
