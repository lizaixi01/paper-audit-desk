import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3515s11

abbrev NonemptyProperFlat (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) : Type :=
  {F : Finset E // Flat F ∧ F ≠ ∅ ∧ F ≠ Finset.univ}

def CoversFlat (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) (F G : Finset E) : Prop :=
  Flat F ∧ Flat G ∧ F ⊆ G ∧ F ≠ G ∧
    ∀ H : Finset E, Flat H → F ⊆ H → H ⊆ G → H = F ∨ H = G

def IsMatroidFlatFamily (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) : Prop :=
  Flat Finset.univ ∧
  (∀ F1 F2 : Finset E, Flat F1 → Flat F2 → Flat (F1 ∩ F2)) ∧
  (∀ (F : Finset E), Flat F → ∀ e : E, e ∉ F →
    ∃! G : Finset E, CoversFlat E Flat F G ∧ e ∈ G) ∧
  Flat ∅

noncomputable def flatIncidence (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) (e : E) :
    MvPolynomial (NonemptyProperFlat E Flat) ℝ :=
  letI : (p : Prop) → Decidable p := Classical.propDecidable
  ((Finset.univ : Finset E).powerset).sum (fun F =>
    if h : Flat F ∧ F ≠ ∅ ∧ F ≠ Finset.univ then
      if e ∈ F then
        MvPolynomial.X (⟨F, h⟩ : NonemptyProperFlat E Flat)
      else 0
    else 0)

def IncomparableFlat (E : Type) (F G : Finset E) : Prop :=
  ¬ F ⊆ G ∧ ¬ G ⊆ F

noncomputable def chowIdeal (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) :
    Ideal (MvPolynomial (NonemptyProperFlat E Flat) ℝ) :=
  Ideal.span
    ({p : MvPolynomial (NonemptyProperFlat E Flat) ℝ |
        ∃ i1 i2 : E, i1 ≠ i2 ∧
          p = flatIncidence E Flat i1 - flatIncidence E Flat i2} ∪
     {p : MvPolynomial (NonemptyProperFlat E Flat) ℝ |
        ∃ F1 F2 : NonemptyProperFlat E Flat,
          IncomparableFlat E F1.1 F2.1 ∧
          p = MvPolynomial.X F1 * MvPolynomial.X F2})

noncomputable abbrev ChowRing (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) : Type :=
  MvPolynomial (NonemptyProperFlat E Flat) ℝ ⧸ chowIdeal E Flat

noncomputable def degreeQMonomialImages (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) (q : ℕ) : Set (ChowRing E Flat) :=
  {y : ChowRing E Flat |
    ∃ s : (NonemptyProperFlat E Flat) →₀ ℕ,
      s.support.sum (fun a => s a) = q ∧
      y = Ideal.Quotient.mk (chowIdeal E Flat)
            (MvPolynomial.monomial s (1 : ℝ))}

noncomputable def chowPiece (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) (q : ℕ) :
    Submodule ℝ (ChowRing E Flat) :=
  Submodule.span ℝ (degreeQMonomialImages E Flat q)

def IsChowGradedDecomposition (E : Type) [Fintype E] [DecidableEq E]
    (Flat : Finset E → Prop) : Prop :=
  (⨆ q : ℕ, chowPiece E Flat q) = ⊤ ∧
  (∀ q : ℕ,
    chowPiece E Flat q ⊓
      (⨆ k : {k : ℕ // k ≠ q}, chowPiece E Flat k.1) = ⊥)

def claim_1 : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] (Flat : Finset E → Prop),
    IsMatroidFlatFamily E Flat →
      IsChowGradedDecomposition E Flat

end Audit.A3515s11
