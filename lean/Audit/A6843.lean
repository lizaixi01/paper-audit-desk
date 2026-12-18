import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6843

/-- 式 (5) 的解数平凡上界：p 素数，F 为 p 元或 p^2 元有限域，H1 H2 为 F^× 的子群，b ≠ 1，|H1| ≥ |H2|，则 x + b/x = y + 1/y 的 (x,y) ∈ H1×H2 解至多 2|H2| 个。 -/
def claim_13 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F],
    (Fintype.card F = p ∨ Fintype.card F = p ^ 2) →
    ∀ (b : F) (H1 H2 : Subgroup Fˣ), b ≠ 1 → Nat.card H2 ≤ Nat.card H1 →
      Nat.card {xy : Fˣ × Fˣ // xy.1 ∈ H1 ∧ xy.2 ∈ H2 ∧
        (xy.1 : F) + b / (xy.1 : F) = (xy.2 : F) + ((xy.2 : F))⁻¹} ≤ 2 * Nat.card H2

end Audit.A6843
