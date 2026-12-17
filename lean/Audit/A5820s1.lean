import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5820s1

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

private def dot4 (x y : Fin 4 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

private def isPlane (P : Submodule ℝ (Fin 4 → ℝ)) : Prop :=
  Module.finrank ℝ P = 2

def claim_1 : Prop :=
  (∀ P : Submodule ℝ (Fin 4 → ℝ), isPlane P →
    ∃ l r : Fin 3 → ℝ, onS2 l ∧ onS2 r ∧
      (∀ x : Fin 4 → ℝ, x ∈ P ↔ alpha l r x = x) ∧
      (∀ y : Fin 4 → ℝ, (∀ x ∈ P, dot4 x y = 0) → alpha l r y = -y)) ∧
  (∀ l r : Fin 3 → ℝ, onS2 l → onS2 r →
    ∃ P : Submodule ℝ (Fin 4 → ℝ), isPlane P ∧
      (∀ x : Fin 4 → ℝ, x ∈ P ↔ alpha l r x = x)) ∧
  (∀ l r l' r' : Fin 3 → ℝ, onS2 l → onS2 r → onS2 l' → onS2 r' →
    ((∀ x : Fin 4 → ℝ, alpha l r x = x ↔ alpha l' r' x = x) ↔
      (l' = l ∧ r' = r) ∨ (l' = -l ∧ r' = -r)))

end Audit.A5820s1
