import Audit.A5510
import Audit.A5510s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8787

-- Membership in Icc unfolds to precisely the conjunction in ex52_u.
-- Different implementations of its Decidable instance cannot affect ite.
private theorem sameFamily27 : Audit.A5510.ex52_u = Audit.A5510s22.profile := by
  funext k x
  let p : Prop := -(k : ℝ) ≤ x ∧ x ≤ 0
  let d : Decidable (x ∈ Set.Icc (-(k : ℝ)) 0) := inferInstance
  exact congrArg (fun dec : Decidable p => @ite ℝ p dec (Real.exp x) 0)
    (Subsingleton.elim (Classical.propDecidable p) d)

-- The common property is transported without solving any supremum.
theorem solution : Audit.A5510.claim_22 ↔ Audit.A5510s22.claim_1 := by
  let property27 := fun u : ℕ → ℝ → ℝ =>
    ∀ m n : ℕ, 0 < n → n ≤ m →
      Audit.A5510.conv52_supDist (u m) (u n) = Real.exp (-(n : ℝ))
  exact Iff.of_eq (congrArg property27 sameFamily27)

end Sub.S8787
