import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s12

open scoped NNReal


structure BHyp where
  Vset : Finset ℕ
  E : Finset (Finset ℕ)
  B : Finset (Finset ℕ × Finset ℕ)

def ind (S : Finset ℕ) : Finset ℕ → ℝ :=
  fun T => if T = S then 1 else 0

def tFun (A B : Finset ℕ) : Finset ℕ → ℝ :=
  ind (A ∪ B) - ind A - ind B + ind (A ∩ B)

def frameEdges (M : BHyp) : Finset (Finset ℕ) :=
  M.E.filter (fun e => e.card = 2)

def degInFrame (M : BHyp) (v : ℕ) : ℕ :=
  ((frameEdges M).filter (fun e => v ∈ e)).card

def hFun (M : BHyp) : Finset ℕ → ℝ :=
  - ind M.Vset
    + (∑ e ∈ frameEdges M, ind e)
    - (∑ v ∈ M.Vset, ((degInFrame M v : ℝ) - 1) • ind {v})

def Wsub (M : BHyp) : Submodule ℝ (Finset ℕ → ℝ) :=
  Submodule.span ℝ {x | ∃ A B, (A, B) ∈ M.B ∧ x = tFun A B}

def coneGen : Set (Finset ℕ → ℝ) :=
  {x | (∃ A B, x = tFun A B) ∨ (∃ A, x = ind A)}

def Qcone : Submodule ℝ≥0 (Finset ℕ → ℝ) :=
  Submodule.span ℝ≥0 coneGen

def IsThick (M : BHyp) : Prop :=
  ∃ w ∈ Wsub M, ∃ a : ℝ, ∃ z ∈ Qcone, hFun M = w + a • ind ∅ + z

def subHyper (M : BHyp) (L : Finset ℕ) : BHyp where
  Vset := L
  E := M.E.filter (fun e => e ⊆ L)
  B := M.B.filter (fun p => p.1 ⊆ L ∧ p.2 ⊆ L)

def spansForest (M : BHyp) (X : Finset ℕ) : Prop :=
  ∀ S ⊆ X, S.Nonempty →
    ((frameEdges M).filter (fun e => e ⊆ S)).card < S.card

def IsGlue (M : BHyp) (L X : Finset ℕ) (M' : BHyp) : Prop :=
  ∃ τ1 τ2 : ℕ → ℕ,
    (∀ a ∈ M.Vset, ∀ b ∈ M.Vset, τ1 a = τ1 b → a = b)
    ∧ (∀ a ∈ L, ∀ b ∈ L, τ2 a = τ2 b → a = b)
    ∧ (∀ v1 ∈ M.Vset, ∀ v2 ∈ L, τ1 v1 = τ2 v2 ↔ v1 ∈ X ∧ v2 = v1)
    ∧ M'.Vset = M.Vset.image τ1 ∪ L.image τ2
    ∧ M'.E =
        (M.E.image (fun e => e.image τ1)
          ∪ ((subHyper M L).E.image (fun e => e.image τ2))
          ∪ (((M.E ×ˢ (subHyper M L).E).filter
                (fun p => X ⊆ p.1 ∧ X ⊆ p.2)).image
              (fun p => p.1.image τ1 ∪ p.2.image τ2)))
    ∧ M'.B =
        (M.B.image (fun p => (p.1.image τ1, p.2.image τ1))
          ∪ ((subHyper M L).B.image (fun p => (p.1.image τ2, p.2.image τ2)))
          ∪ (((M.E ×ˢ (subHyper M L).E).filter
                (fun p => X ⊆ p.1 ∧ X ⊆ p.2)).image
              (fun p => (p.1.image τ1, p.2.image τ2))))

inductive InC : BHyp → Prop where
  | trivial :
      InC
        { Vset := {1, 2}
          E := {{1, 2}}
          B := ∅ }
  | step {M M' : BHyp} {L X : Finset ℕ}
      (_ : InC M)
      (_ : L ∈ M.E)
      (_ : X ⊆ L)
      (_ : IsGlue M L X M')
      (_ : spansForest M X) :
      InC M'

def claim_1 : Prop :=
  ∀ M : BHyp, InC M →
    (∀ L ∈ M.E, IsThick (subHyper M L)) ∧ IsThick M

end Audit.A3076s12
