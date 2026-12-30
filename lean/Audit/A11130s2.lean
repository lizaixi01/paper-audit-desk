import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Equiv.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11130s2

open Finset

def lastTwo {r : ℕ} (d : Fin r → ℕ) : Prop :=
  ∃ i : Fin r, i.val + 2 = r ∧ 2 ∣ d i

def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (r : ℕ) (d : Fin r → ℕ),
    (∀ i, 1 < d i) → (∀ i j, i ≤ j → d i ∣ d j) →
    Nonempty (G ≃+ (∀ i, ZMod (d i))) →
    ((∑ g : G, g) = 0 ↔ Odd (Fintype.card G) ∨ lastTwo d)

end Audit.A11130s2
