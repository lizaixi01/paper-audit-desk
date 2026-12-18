import Audit.A3454
import Audit.A3454s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3454s12

open scoped BigOperators Classical

theorem lcd_iff {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) :
    Audit.A3454.IsEuclideanLCD C ↔ Audit.A3454s12.complementaryDual C := by
  unfold Audit.A3454.IsEuclideanLCD Audit.A3454s12.complementaryDual
  rw [Submodule.eq_bot_iff]
  constructor
  · intro h x hx hd
    exact h x ⟨hx,hd⟩
  · intro h x hx
    exact h x hx.1 hx.2

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3454.claim_12 ↔ Audit.A3454s12.claim_1 := by
  unfold Audit.A3454.claim_12 Audit.A3454s12.claim_1
  constructor
  · intro h p m hp hm F _ _ _ hF k hk hdiv hlt
    obtain ⟨C,hk',hlcd,hmds⟩ := h p m hp hm F hF k hk hdiv hlt
    exact ⟨C,hk',hmds,(lcd_iff C).mp hlcd⟩
  · intro h p m hp hm F _ _ _ hF k hk hdiv hlt
    obtain ⟨C,hk',hmds,hlcd⟩ := h p m hp hm F hF k hk hdiv hlt
    exact ⟨C,hk',(lcd_iff C).mpr hlcd,hmds⟩

end Sub.S3454s12
