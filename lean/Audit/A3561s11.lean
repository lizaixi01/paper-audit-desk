import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s11

open Classical in
noncomputable def monomialOfSet {K X : Type*} [CommSemiring K] [Fintype X] [DecidableEq X]
    (s : Set X) : MvPolynomial X K :=
  ∏ x ∈ Finset.univ.filter (· ∈ s), MvPolynomial.X x

noncomputable def edgeIdealOf {K X : Type*} [CommSemiring K] [Fintype X] [DecidableEq X]
    (E : Set (Set X)) : Ideal (MvPolynomial X K) :=
  Ideal.span {m | ∃ e ∈ E, m = monomialOfSet e}

def isVertexCover {X : Type*} (E : Set (Set X)) (C : Set X) : Prop :=
  ∀ e ∈ E, ¬ e ⊆ Set.univ \ C

open Classical in
noncomputable def idealOfCoversOf {K X : Type*} [CommSemiring K] [Fintype X] [DecidableEq X]
    (E : Set (Set X)) : Ideal (MvPolynomial X K) :=
  Ideal.span {m | ∃ C : Set X, isVertexCover E C ∧ m = monomialOfSet C}

def verticesInPrime {K X : Type*} [CommSemiring K]
    (p : Ideal (MvPolynomial X K)) : Set X :=
  {x | MvPolynomial.X x ∈ p}

def inducedEdges {X : Type*} (E : Set (Set X)) (S : Set X) : Set (Set X) :=
  {e | e ∈ E ∧ e ⊆ S}

def hasColoring {X : Type*} (E : Set (Set X)) (d : ℕ) : Prop :=
  ∃ col : X → Fin d, ∀ e ∈ E, ∃ a ∈ e, ∃ b ∈ e, col a ≠ col b

noncomputable def chromaticNumber {X : Type*} (E : Set (Set X)) : ℕ :=
  sInf {d | hasColoring E d}

def isCriticallyChromatic {X : Type*} (E : Set (Set X)) (S : Set X) (d : ℕ) : Prop :=
  chromaticNumber (inducedEdges E S) = d ∧
    ∀ x ∈ S, chromaticNumber (inducedEdges E (S \ {x})) < d

noncomputable def cliqueNumber {X : Type*} (E : Set (Set X)) (S : Set X) : ℕ :=
  sSup {n | ∃ T : Set X, T ⊆ S ∧
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ({a, b} : Set X) ∈ E) ∧ T.ncard = n}

def isPerfectGraph {X : Type*} (E : Set (Set X)) : Prop :=
  ∀ S : Set X, chromaticNumber (inducedEdges E S) = cliqueNumber E S

def isCliqueOn {X : Type*} (E : Set (Set X)) (S : Set X) (bound : ℕ) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ({a, b} : Set X) ∈ E) ∧ S.ncard ≤ bound

def inAss {K X : Type*} [CommRing K] (I : Ideal (MvPolynomial X K)) (t : ℕ)
    (p : Ideal (MvPolynomial X K)) : Prop :=
  Ideal.IsPrime p ∧ ∃ c : MvPolynomial X K, ∀ r : MvPolynomial X K,
    (r ∈ p ↔ r * c ∈ I ^ t)

def isMonomialPrime {K X : Type*} [CommRing K] (p : Ideal (MvPolynomial X K)) : Prop :=
  Ideal.IsPrime p ∧ p = Ideal.span (MvPolynomial.X '' verticesInPrime p)

def isClutter {X : Type*} (E : Set (Set X)) : Prop :=
  ∀ f₁ ∈ E, ∀ f₂ ∈ E, f₁ ≠ f₂ → ¬ f₁ ⊆ f₂

def isGraphEdges {X : Type*} (E : Set (Set X)) : Prop :=
  ∀ e ∈ E, ∃ a : X, ∃ b : X, a ≠ b ∧ e = ({a, b} : Set X)

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] (X : Type) [Fintype X] [DecidableEq X]
    (E : Set (Set X)), isClutter E →
    ∀ (p : Ideal (MvPolynomial X K)), isMonomialPrime p →
    ∀ d : ℕ,
      (isCriticallyChromatic E (verticesInPrime p) (d + 1) →
        inAss (idealOfCoversOf E) d p ∧
          ∀ t : ℕ, t ≤ d - 1 → ¬ inAss (idealOfCoversOf E) t p) ∧
      ∀ (G : Set (Set X)), isGraphEdges G → isPerfectGraph G →
        ∀ t : ℕ, inAss (idealOfCoversOf G) t p ↔
          isCliqueOn G (verticesInPrime p) (t + 1)

end Audit.A3561s11
