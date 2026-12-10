import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.GroupWithZero.Action.Units

set_option autoImplicit false

namespace Audit.A1885

inductive Infected {n : Nat} (edges : Finset (Fin n) → Prop) (seed : Finset (Fin n)) :
    Fin n → Prop
  | starting {v : Fin n} : v ∈ seed → Infected edges seed v
  | forced {v : Fin n} (edge : Finset (Fin n)) :
      edges edge → v ∈ edge →
      (∀ u ∈ edge, u ≠ v → Infected edges seed u) → Infected edges seed v

def claim_1 : Prop :=
  ∀ (n : Nat) (K W : Type) [Field K] [AddCommGroup W] [Module K W]
    (edges : Finset (Fin n) → Prop) (seed : Finset (Fin n)) (f : Fin n → W),
    Submodule.span K (Set.range f) = ⊤ →
    (∀ edge, edges edge →
      ∃ coeff : Fin n → K, (∀ u ∈ edge, coeff u ≠ 0) ∧
        (∑ u ∈ edge, coeff u • f u) = 0) →
    (∀ v, Infected edges seed v) →
    Module.finrank K W ≤ seed.card

end Audit.A1885
