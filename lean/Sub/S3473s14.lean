import Audit.A3473
import Audit.A3473s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3473s14

theorem code_eq (m k : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    (pi : F) : Audit.A3473.codeC (p:=3) m k pi = Audit.A3473s14.code m k pi := by
  unfold Audit.A3473.codeC Audit.A3473s14.code
  change LinearMap.range (Audit.A3473.codewordCLinearMap (p:=3) m k pi) =
    Submodule.span (ZMod 3) (Set.range (Audit.A3473.codewordCLinearMap (p:=3) m k pi))
  rw [← LinearMap.coe_range, Submodule.span_eq]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3473.claim_14 ↔ Audit.A3473s14.claim_1 := by
  unfold Audit.A3473.claim_14 Audit.A3473s14.claim_1
  constructor
  · intro h F _ _ _ hc pi hp
    have H := h F hc pi hp
    rw [code_eq] at H
    exact H
  · intro h F _ _ _ hc pi hp
    rw [code_eq]
    exact h F hc pi hp

end Sub.S3473s14
