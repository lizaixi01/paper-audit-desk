import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1771

noncomputable def qCauchy (q : ℝ) : Nat → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | n+1, y, x => (y-x) * qCauchy q n y (q*x)

noncomputable def qFactorial (q : ℝ) : Nat → ℝ
  | 0 => 1
  | n+1 => qFactorial q n * (1-q^(n+1))

noncomputable def thetaAction (q : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (f (q⁻¹*x) y - f x (q*y)) / (q⁻¹*x-y)

noncomputable def thetaPower (q : ℝ) : Nat → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ
  | 0, f => f
  | k+1, f => thetaAction q (thetaPower q k f)

def claim_1 : Prop :=
  ∀ (q x y : ℝ) (n k : Nat), 0 < q → q < 1 → 0 < x → y < 0 → k ≤ n →
    thetaPower q k (fun a b => qCauchy q n b a) x y =
      (-1 : ℝ)^k * (qFactorial q n / qFactorial q (n-k)) * qCauchy q (n-k) y x

end Audit.A1771
