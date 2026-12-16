import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4552s3

open Set Filter
open scoped Classical

variable (K : Type) [Field K] {F : Type} [Field F] [Algebra K F] {r e : ℕ}

def vars (x : F) (p : Fin r → F) (s : Fin e → F) : Unit ⊕ (Fin r ⊕ Fin e) → F :=
  Sum.elim (fun _ => x) (Sum.elim p s)

noncomputable def intermediateRing (x : F) (p : Fin r → F) (s : Fin e → F) (j : ℕ) : Subring F :=
  Subring.closure ((↑(IntermediateField.adjoin K {x}) : Set F) ∪ range p ∪
    range (fun i => (p i)⁻¹) ∪ s '' {i | i.val < j})

def tower (σ : RingAut F) (x : F) (p a : Fin r → F) (s f : Fin e → F) : Prop :=
  AlgebraicIndependent K (vars x p s) ∧ IntermediateField.adjoin K (range (vars x p s)) = ⊤ ∧
  {u | σ u = u} = range (algebraMap K F) ∧ σ x = x + 1 ∧
  (∀ i, a i ≠ 0 ∧ a i ∈ IntermediateField.adjoin K {x} ∧ σ (p i) = a i * p i) ∧
  (∀ j, f j ≠ 0 ∧ f j ∈ intermediateRing K x p s j.val ∧ σ (s j) = s j + f j)

def claim_1 : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (σ : RingAut F)
    (x : F) (r e : ℕ) (p a : Fin r → F) (s f : Fin e → F),
    tower K σ x p a s f →
      let R := intermediateRing K x p s e
      ∀ g : F, σ g - g ∈ R → g ∈ R

end Audit.A4552s3
