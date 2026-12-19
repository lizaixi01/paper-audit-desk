import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030s84

open Polynomial

-- A word is represented by its unique interpolating polynomial of degree below the length.
noncomputable def mismatches {K : Type} [Field K] (D : Finset K) (u f : K[X]) : ℕ := by
  classical
  exact (D.filter fun x => u.eval x ≠ f.eval x).card

def deep {K : Type} [Field K] (D : Finset K) (k : ℕ) (u : K[X]) : Prop :=
  IsLeast {t : ℕ | ∃ f : K[X], f.natDegree < k ∧ mismatches D u f = t} (D.card - k)

def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ P : ℕ, ∀ p : ℕ, ∀ hp : Nat.Prime p, P ≤ p → k ≤ p-1 →
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    let D := (Finset.univ : Finset (ZMod p)).erase 0
    ∀ u : (ZMod p)[X], k ≤ u.natDegree → u.natDegree < p-1 →
      (deep D k u ↔ u.natDegree = k)

end Audit.A4030s84
