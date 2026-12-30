import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10905s1

open scoped BigOperators

noncomputable def deltaEntry {d : ℕ} (i j : Fin d) : ℝ := if i = j then 1 else 0

noncomputable def auxiliary {d : ℕ} (i j k l : Fin d) : ℝ :=
  deltaEntry i j * deltaEntry k l + deltaEntry i k * deltaEntry j l +
    deltaEntry i l * deltaEntry j k

noncomputable def inputBit (b : Bool) : ℝ := if b then 1 else -1

noncomputable def observed {d : ℕ} (A : Fin d → Fin d → ℝ) (x : Fin d → Bool)
    (i : Fin d) : ℝ := ∑ a, A i a * inputBit (x a)

noncomputable def tensorEntry {d : ℕ} (A : Fin d → Fin d → ℝ)
    (i j k l : Fin d) : ℝ := ∑ a, A i a * A j a * A k a * A l a

def claim_1 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ A : Fin d → Fin d → ℝ,
    (∀ i j, ∑ a, A i a * A j a = deltaEntry i j) →
    ∀ i j k l : Fin d,
      (∑ x : Fin d → Bool,
        (auxiliary i j k l -
          observed A x i * observed A x j * observed A x k * observed A x l) / 2) /
        (Fintype.card (Fin d → Bool) : ℝ) = tensorEntry A i j k l

end Audit.A10905s1
