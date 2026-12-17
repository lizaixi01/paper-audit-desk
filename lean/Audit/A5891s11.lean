import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Algebra.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5891s11

open scoped Classical

def termValue {n : ℕ} {A : Type} [Ring A] (σ : Equiv.Perm (Fin n)) (x : Fin n → A) : A :=
  ((List.finRange n).map (fun i => x (σ i))).prod

noncomputable def evalPoly {F A : Type} [Field F] [Ring A] [Algebra F A] {n : ℕ}
    (c : Equiv.Perm (Fin n) → F) (x : Fin n → A) : A :=
  ∑ σ, c σ • termValue σ x

def claim_1 : Prop :=
  ∀ (F A : Type) [Field F] [CharZero F] [Ring A] [Algebra F A]
    (n : ℕ), 1 ≤ n → ∀ (x : Fin n → A) (σ : Equiv.Perm (Fin n)),
    evalPoly (F := F) (fun τ => if τ = σ then 1 else 0) x =
      ((List.finRange n).map (fun i => x (σ i))).prod

end Audit.A5891s11
