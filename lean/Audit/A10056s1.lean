import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Module.Pi

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10056s1

open scoped Classical
variable {K : Type} [Field K] {n : ℕ}

noncomputable def wt (u : Fin n → K) : ℕ := (Finset.univ.filter fun i => u i ≠ 0).card

def minimalCode (C : Submodule K (Fin n → K)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, (∀ i, v i ≠ 0 → u i ≠ 0) → ∃ a : K, v = a • u

def attained (C : Submodule K (Fin n → K)) (w : ℕ) : Prop :=
  ∃ v ∈ C, v ≠ 0 ∧ wt v = w

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (C : Submodule F (Fin n → F)) (a b : ℕ),
    attained C a → attained C b → (∀ v ∈ C, v ≠ 0 → a ≤ wt v ∧ wt v ≤ b) →
      (Fintype.card F - 1) * b < Fintype.card F * a → minimalCode C

end Audit.A10056s1
