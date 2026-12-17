import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5820s3

private def qmul (a b : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3
  | 1 => a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2
  | 2 => a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1
  | 3 => a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0

private def qconj (a : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => a 0
  | 1 => -a 1
  | 2 => -a 2
  | 3 => -a 3

private def pureQ (v : Fin 3 → ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => v 0
  | 2 => v 1
  | 3 => v 2

private def onS2 (v : Fin 3 → ℝ) : Prop :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1

private def alpha (l r : Fin 3 → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  qmul (qmul (qconj (pureQ l)) x) (pureQ r)

def claim_1 : Prop :=
  ∀ l r : Fin 3 → ℝ, onS2 l → onS2 r →
    ∀ x : Fin 4 → ℝ, alpha (-l) (-r) x = x ↔ alpha l r x = x

end Audit.A5820s3
