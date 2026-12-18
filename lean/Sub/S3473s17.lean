import Audit.A3473
import Audit.A3473s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3473s17

theorem code_eq (m k : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    (pi : F) : Audit.A3473.codeC (p:=3) m k pi = Audit.A3473s17.code m k pi := by
  unfold Audit.A3473.codeC Audit.A3473s17.code
  change LinearMap.range (Audit.A3473.codewordCLinearMap (p:=3) m k pi) =
    Submodule.span (ZMod 3) (Set.range (Audit.A3473.codewordCLinearMap (p:=3) m k pi))
  rw [← LinearMap.coe_range, Submodule.span_eq]

theorem dual_eq {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    Audit.A3473.dualCode C = Audit.A3473s17.dual C := by
  unfold Audit.A3473s17.dual
  change _ = Submodule.span (ZMod 3) (Audit.A3473.dualCode C : Set (Fin n → ZMod 3))
  rw [Submodule.span_eq]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3473.claim_17 ↔ Audit.A3473s17.claim_1 := by
  unfold Audit.A3473.claim_17 Audit.A3473s17.claim_1
  constructor
  · intro h m k hm hk e s hs hs3 he ho F _ _ _ hc pi hp
    have H := h m k hm hk hs hs3 he ho F hc pi hp
    rw [dual_eq,code_eq] at H
    exact H
  · intro h m k hm hk e s hs hs3 he ho F _ _ _ hc pi hp
    rw [dual_eq,code_eq]
    exact h m k hm hk hs hs3 he ho F hc pi hp

end Sub.S3473s17
