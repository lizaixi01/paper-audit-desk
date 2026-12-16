import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s7

def invS (Fq Fqn : Type) [Field Fq] [Fintype Fq] [Field Fqn] [Fintype Fqn]
    [Algebra Fq Fqn] (α : Fqnˣ) (X : Submodule Fq Fqn) :
    Set (ZMod (Fintype.card Fqn - 1)) :=
  { d | ∃ x y : ZMod (Fintype.card Fqn - 1),
    x ≠ y ∧ (α : Fqn) ^ x.val ∈ X ∧ (α : Fqn) ^ y.val ∈ X ∧ d = x - y }

def claim_1 : Prop :=
  ∀ (Fq Fqn : Type) [Field Fq] [Fintype Fq] [Field Fqn] [Fintype Fqn]
    [Algebra Fq Fqn] (n k : ℕ),
    Module.finrank Fq Fqn = n →
    ∀ (α : Fqnˣ), (∀ u : Fqnˣ, ∃ i : ℕ, α ^ i = u) →
    ∀ (X Y : Submodule Fq Fqn),
      Module.finrank Fq X = k →
      Module.finrank Fq Y = k →
      (∃ i : ℕ, ∀ v : Fqn, v ∈ Y ↔ ∃ u ∈ X, (α : Fqn) ^ i * u = v) →
      invS Fq Fqn α X = invS Fq Fqn α Y

end Audit.A2706s7
