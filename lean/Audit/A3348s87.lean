import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s87

def deep_hole_condition (F : Type*) [Field F] [Fintype F] (D : Set F) (u : F → F) (k : ℕ) : Prop :=
  (∀ v : Polynomial F, v.natDegree ≤ k - 1 →
    {x ∈ D | v.eval x = u x}.ncard ≤ k) ∧
  (∃ v : Polynomial F, v.natDegree ≤ k - 1 ∧
    {x ∈ D | v.eval x = u x}.ncard = k)

def claim_1 : Prop :=
  ∀ c : ℕ, ∃ Q : ℕ, ∀ (F : Type*) [Field F] [Fintype F],
    let q := Fintype.card F
    let p := ringChar F
    Nat.Prime p → p < q → q ≥ Q → q > c → q > 3 →
    ∀ D : Set F, D.ncard = q - c → D.Nonempty →
    ∀ k : ℕ, 2 < k → k < q - 3 → k ≤ q - c →
    ∀ u : F → F,
    (∃ P : Polynomial F, P.natDegree = k + 1 ∧
      P.natDegree ≤ q - c - 1 ∧
      ∀ x ∈ D, P.eval x = u x) →
    ¬ deep_hole_condition F D u k

end Audit.A3348s87
