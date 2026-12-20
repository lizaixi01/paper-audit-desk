import Mathlib
import Audit.A3500
import Audit.A3500s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3500s18

open scoped BigOperators

theorem solution : Audit.A3500.claim_18 ↔ Audit.A3500s18.claim_1 := by
  unfold Audit.A3500.claim_18 Audit.A3500s18.claim_1
  have eq (n : ℕ) (v : Fin n → Bool) (i : Fin n) :
      Function.update v i (!v i) = Audit.A3500.flipAt v i := by
    funext j
    by_cases e : j=i
    · subst j
      simp only [Function.update_self, Audit.A3500.flipAt, ite_true]
    · simp only [Function.update_of_ne e, Audit.A3500.flipAt, if_neg e]
  constructor
  · intro h n v i
    rw [eq]
    exact h v i
  · intro h n v i
    simpa only [eq, Audit.A3500s18.changed, Audit.A3500.diffSet] using h n v i

end Sub.S3500s18
