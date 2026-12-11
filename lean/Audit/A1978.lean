import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1978

abbrev Point (K : Type) := K × K × K × K

def cubic {K : Type} [Field K] (x : Point K) : K :=
  x.1 + x.1^2*x.2.1 + x.2.2.1^2 + x.2.2.2^3

def scale {K : Type} [Field K] (t : K) (x : Point K) : Point K :=
  (t^6*x.1,x.2.1/t^6,t^3*x.2.2.1,t^2*x.2.2.2)

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] (t : K) (x : Point K), t ≠ 0 →
    cubic (scale t x) = t^6*cubic x ∧ (cubic (scale t x) = 0 ↔ cubic x = 0)

def claim_2 : Prop :=
  ∀ (K : Type) [Field K] (s t : K) (x : Point K), s ≠ 0 → t ≠ 0 →
    scale 1 x = x ∧ scale s (scale t x) = scale (s*t) x

end Audit.A1978
