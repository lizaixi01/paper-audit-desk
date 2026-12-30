import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ModEq

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11130s1

open Finset
variable {r : ℕ}

abbrev Tuples (d : Fin r → ℕ) := ∀ i, Fin (d i)

def serial (d : Fin r → ℕ) (a : Tuples d) : ℕ :=
  ∑ i : Fin r, (a i).val * ∏ j ∈ Iio i, d j

def sigmaT (d : Fin r → ℕ) (y : ℕ → ℕ) : ∀ i, ZMod (d i) :=
  ∑ a : Tuples d, y (serial d a) • (fun i => ((a i).val : ZMod (d i)))

def digitSum (d : Fin r → ℕ) (y : ℕ → ℕ) (i : Fin r) : ℕ :=
  ∑ k : Fin (d i), k.val *
    ∑ a ∈ univ.filter (fun a : Tuples d => a i = k), y (serial d a)

def claim_1 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ), (∀ i, 1 < d i) →
    (∀ i j, i ≤ j → d i ∣ d j) → ∀ y : ℕ → ℕ,
    sigmaT d y = 0 ↔ ∀ i, Nat.ModEq (d i) (digitSum d y i) 0

end Audit.A11130s1
