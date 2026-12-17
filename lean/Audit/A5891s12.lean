import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Algebra.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5891s12

open scoped Classical

def termValue {n : ℕ} {A : Type} [Ring A] (σ : Equiv.Perm (Fin n)) (x : Fin n → A) : A :=
  ((List.finRange n).map (fun i => x (σ i))).prod

noncomputable def evalPoly {F A : Type} [Field F] [Ring A] [Algebra F A] {n : ℕ}
    (c : Equiv.Perm (Fin n) → F) (x : Fin n → A) : A :=
  ∑ σ, c σ • termValue σ x

def claim_1 : Prop :=
  ∀ (F A : Type) [Field F] [CharZero F] [Ring A] [Algebra F A]
    (n : ℕ), 1 ≤ n → ∀ (x : Fin n → A) (a : F) (c d : Equiv.Perm (Fin n) → F),
    evalPoly (a • c + d) x = a • evalPoly c x + evalPoly d x

end Audit.A5891s12
