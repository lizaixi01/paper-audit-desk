import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9840s1

def admissibleFactor (c : ℝ) : Prop :=
  1 < c ∧
    ∀ n k : ℕ, 0 < k → 2 * k < n →
    ∀ F : Finset (Finset (Fin n)), (∀ S ∈ F, S.card = k) →
    (∀ S ∈ F, ∀ T ∈ F, ∃ i, i ∈ S ∧ i ∈ T) →
    let d := Finset.univ.sup (fun i : Fin n => (F.filter fun S => i ∈ S).card)
    (d : ℝ) + c * ((F.card : ℝ) - d) ≤ ((n - 1).choose (k - 1) : ℝ)

def claim_1 : Prop :=
  ∃ C : ℝ, admissibleFactor C ∧ ∀ c : ℝ, admissibleFactor c → c ≤ C

end Audit.A9840s1
