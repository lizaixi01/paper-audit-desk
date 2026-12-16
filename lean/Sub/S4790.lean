import Audit.A4637
import Audit.A4637s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4790

lemma divisorSum_eq_sigmaSum (n : ℕ) :
    Audit.A4637.divisorSum n = (Audit.A4637s1.sigmaSum n : ℝ) := by
  rw [Audit.A4637.divisorSum, Audit.A4637s1.sigmaSum]
  simp [ArithmeticFunction.sigma_apply]

lemma robin_iff (n : ℕ) : Audit.A4637.robinIneq n ↔ Audit.A4637s1.robinInequality n := by
  rw [Audit.A4637.robinIneq, Audit.A4637s1.robinInequality, Audit.A4637s1.expGamma, divisorSum_eq_sigmaSum]

theorem solution : Audit.A4637.claim_1 ↔ Audit.A4637s1.claim_1 := by
  unfold Audit.A4637.claim_1 Audit.A4637s1.claim_1
  have hiff : (∀ n : ℕ, 5041 ≤ n → Audit.A4637.robinIneq n) ↔
      (∀ n : ℕ, 5041 ≤ n → Audit.A4637s1.robinInequality n) := by
    constructor <;> intro h n hn <;> specialize h n hn
    · simpa [robin_iff] using h
    · simpa [robin_iff] using h
  rw [hiff]

end Sub.S4790
