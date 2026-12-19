import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030s87

open Polynomial

-- A word is represented by its unique interpolating polynomial of degree below the length.
noncomputable def mismatches {K : Type} [Field K] (D : Finset K) (u f : K[X]) : ℕ := by
  classical
  exact (D.filter fun x => u.eval x ≠ f.eval x).card

def deep {K : Type} [Field K] (D : Finset K) (k : ℕ) (u : K[X]) : Prop :=
  IsLeast {t : ℕ | ∃ f : K[X], f.natDegree < k ∧ mismatches D u f = t} (D.card - k)

def claim_1 : Prop :=
  ∀ missing : ℕ, ∃ Q : ℕ,
    ∀ (K : Type) [Field K] [Fintype K] (D : Finset K) (k : ℕ) (u : K[X]),
      let q := Fintype.card K
      Q ≤ q → D.card + missing = q → 2 < k → k+3 < q →
      u.natDegree = k+1 → u.natDegree < D.card → ¬ deep D k u

end Audit.A4030s87
