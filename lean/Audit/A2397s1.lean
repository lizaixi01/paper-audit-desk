import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2397s1

noncomputable def wtopToReal : WithTop ℕ → ℝ
  | some n => (n : ℝ)
  | none => 0

noncomputable def d1 : WithTop ℕ → WithTop ℕ → ℝ :=
  fun x y => if x ≤ y then 0 else 1 / wtopToReal y

def claim_1 : Prop :=
  ∀ x y : WithTop ℕ, d1 x y = if x ≤ y then 0 else 1 / wtopToReal y

end Audit.A2397s1
