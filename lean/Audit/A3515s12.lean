import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3515s12

def IncomparableSubsets (E : Type) (I₁ I₂ : Finset E) : Prop :=
  ¬ I₁ ⊆ I₂ ∧ ¬ I₂ ⊆ I₁

def StrictlySubmodular
    (E : Type) [Fintype E] [DecidableEq E]
    (c : Finset E → ℝ) : Prop :=
  c (∅ : Finset E) = 0 ∧ c Finset.univ = 0 ∧
    ∀ I₁ I₂ : Finset E,
      IncomparableSubsets E I₁ I₂ →
        c I₁ + c I₂ > c (I₁ ∩ I₂) + c (I₁ ∪ I₂)

def FlatCovers
    (E : Type) (Flat : Finset E → Prop) (F G : Finset E) : Prop :=
  Flat F ∧ Flat G ∧ F ⊆ G ∧ F ≠ G ∧
    ∀ H : Finset E, Flat H → F ⊆ H → H ⊆ G → H = F ∨ H = G

def IsMatroidFlatSystem
    (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) : Prop :=
  Flat Finset.univ ∧
  (∀ F₁ F₂ : Finset E, Flat F₁ → Flat F₂ → Flat (F₁ ∩ F₂)) ∧
  (∀ F : Finset E, Flat F → ∀ x : E, x ∉ F →
    ∃! G : Finset E, FlatCovers E Flat F G ∧ x ∈ G)

def IsLooplessMatroidFlatSystem
    (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) : Prop :=
  IsMatroidFlatSystem E Flat ∧ Flat (∅ : Finset E)

abbrev FlatVar
    (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) [DecidablePred Flat] : Type :=
  {F : Finset E // Flat F ∧ F ≠ (∅ : Finset E) ∧ F ≠ Finset.univ}

noncomputable def xVar
    (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) [DecidablePred Flat]
    (F : FlatVar E Flat) :
    MvPolynomial (FlatVar E Flat) ℝ :=
  MvPolynomial.X F

noncomputable def ChowIdeal
    (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) [DecidablePred Flat] :
    Ideal (MvPolynomial (FlatVar E Flat) ℝ) :=
  Ideal.span
    {p : MvPolynomial (FlatVar E Flat) ℝ |
      (∃ i₁ i₂ : E, i₁ ≠ i₂ ∧
        p = (∑ F : FlatVar E Flat,
              if i₁ ∈ F.val then xVar E Flat F
              else (0 : MvPolynomial (FlatVar E Flat) ℝ)) -
            (∑ F : FlatVar E Flat,
              if i₂ ∈ F.val then xVar E Flat F
              else (0 : MvPolynomial (FlatVar E Flat) ℝ))) ∨
      (∃ F₁ F₂ : FlatVar E Flat,
        IncomparableSubsets E F₁.val F₂.val ∧
        p = xVar E Flat F₁ * xVar E Flat F₂)}

abbrev ChowRing
    (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) [DecidablePred Flat] : Type :=
  MvPolynomial (FlatVar E Flat) ℝ ⧸ ChowIdeal E Flat

noncomputable def toChow
    (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) [DecidablePred Flat]
    (p : MvPolynomial (FlatVar E Flat) ℝ) : ChowRing E Flat :=
  Ideal.Quotient.mk (ChowIdeal E Flat) p

noncomputable def Lc
    (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) [DecidablePred Flat]
    (c : Finset E → ℝ) : ChowRing E Flat :=
  toChow E Flat
    (∑ F : FlatVar E Flat,
      MvPolynomial.C (c F.val) * xVar E Flat F)

noncomputable def A1
    (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) [DecidablePred Flat] :
    Submodule ℝ (ChowRing E Flat) :=
  Submodule.span ℝ
    (Set.range (fun F : FlatVar E Flat =>
      toChow E Flat (xVar E Flat F)))

noncomputable def K
    (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) [DecidablePred Flat] :
    Set (ChowRing E Flat) :=
  {a : ChowRing E Flat |
    ∃ c : Finset E → ℝ, StrictlySubmodular E c ∧ a = Lc E Flat c}

def claim_1 : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) [DecidablePred Flat],
      IsLooplessMatroidFlatSystem E Flat →
        K E Flat = {a : ChowRing E Flat |
          a ∈ A1 E Flat ∧
          ∃ c : Finset E → ℝ,
            c (∅ : Finset E) = 0 ∧ c Finset.univ = 0 ∧
            (∀ I₁ I₂ : Finset E,
              ¬ I₁ ⊆ I₂ → ¬ I₂ ⊆ I₁ →
                c I₁ + c I₂ > c (I₁ ∩ I₂) + c (I₁ ∪ I₂)) ∧
            a = Lc E Flat c}

end Audit.A3515s12
