import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Algebra.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5891s14

open scoped Classical

def termValue {n : ℕ} {A : Type} [Ring A] (σ : Equiv.Perm (Fin n)) (x : Fin n → A) : A :=
  ((List.finRange n).map (fun i => x (σ i))).prod

noncomputable def evalPoly {F A : Type} [Field F] [Ring A] [Algebra F A] {n : ℕ}
    (c : Equiv.Perm (Fin n) → F) (x : Fin n → A) : A :=
  ∑ σ, c σ • termValue σ x

noncomputable def patternDim {F A G : Type} [Field F] [Ring A] [Algebra F A] {n : ℕ}
    (V : G → Submodule F A) (p : Fin n → G) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range
    (fun σ : Equiv.Perm (Fin n) => fun x : (i : Fin n) → V (p i) =>
      termValue σ (fun i => (x i : A)))))

def claim_1 : Prop :=
  ∀ (F A G : Type) [Field F] [CharZero F] [Ring A] [Algebra F A] [Group G] [Fintype G]
    (V : G → Submodule F A) (n : ℕ), 1 ≤ n → ∀ p q : Fin n → G,
    (∀ g, (Finset.univ.filter (fun i => p i = g)).card =
          (Finset.univ.filter (fun i => q i = g)).card) →
    patternDim V p = patternDim V q

end Audit.A5891s14
