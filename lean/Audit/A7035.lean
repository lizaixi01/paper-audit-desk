import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7035

noncomputable def edgeIdeal {V : Type*} {K : Type*} [Field K] (G : SimpleGraph V) :
    Ideal (MvPolynomial V K) :=
  Ideal.span {f | ∃ v w : V, G.Adj v w ∧ f = (MvPolynomial.X v : MvPolynomial V K) * MvPolynomial.X w}

def IsGapFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃w x y z : V⦄, G.Adj w x → G.Adj y z → w ≠ y → w ≠ z → x ≠ y → x ≠ z →
    ∃ a : V, (a = w ∨ a = x) ∧ ∃ b : V, (b = y ∨ b = z) ∧ G.Adj a b

def IsClawFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
    a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

noncomputable def edgeDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℕ :=
  G.degree x + G.degree y - Fintype.card (G.commonNeighbors x y)

noncomputable def maxEdgeDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (fun p : V × V => if G.Adj p.1 p.2 then edgeDegree G p.1 p.2 else 0)

noncomputable def clawBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (fun p : V × V => if G.Adj p.1 p.2 then G.degree p.1 + G.degree p.2 / 2 + 1 else 0)

noncomputable def pdOfIdeal {V : Type*} {K : Type} [Field K]
    (I : Ideal (MvPolynomial V K)) : WithBot ℕ∞ :=
  CategoryTheory.projectiveDimension
    (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I))

noncomputable def pdOfGraph {V : Type*} {K : Type} [Field K]
    (G : SimpleGraph V) : WithBot ℕ∞ :=
  pdOfIdeal (K := K) (edgeIdeal (K := K) G)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V),
    IsGapFree G → (∀ y : V, G.degree y ≤ G.degree x) → ∀ y : V, G.edist x y ≤ 2

def IsSquarefreeMonomialIdeal {V : Type*} {K : Type} [Field K]
    (I : Ideal (MvPolynomial V K)) : Prop :=
  ∃ A : Set (V →₀ ℕ), (∀ a ∈ A, ∀ i : V, a i ≤ 1) ∧
    I = Ideal.span ((fun a : V →₀ ℕ => MvPolynomial.monomial a 1) '' A)

noncomputable def varSpan {n : ℕ} (K : Type) [Field K] (i : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {f | ∃ t : Fin n, (t : ℕ) < i ∧ f = (MvPolynomial.X t : MvPolynomial (Fin n) K)}

def claim_2 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (I : Ideal (MvPolynomial (Fin n) K)) (i : ℕ) (hi : i ≤ n),
    IsSquarefreeMonomialIdeal I →
    (∃ j : ℕ, ∃ (hj1 : 1 ≤ j), ∃ (hji : j ≤ i),
      pdOfIdeal I = pdOfIdeal ((I + varSpan K (j - 1)).colon
        {(MvPolynomial.X ⟨j - 1, by omega⟩ : MvPolynomial (Fin n) K)})) ∨
    pdOfIdeal I = pdOfIdeal (I + varSpan K i)

def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (maxEdgeDegree G : ℕ∞) * (pdOfGraph (K := K) G).unbotD ⊤ ≤
      (Fintype.card V : ℕ∞) * ((maxEdgeDegree G - 1 : ℕ) : ℕ∞)

def claim_4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    IsClawFree G →
    (clawBound G : ℕ∞) * (pdOfGraph (K := K) G).unbotD ⊤ ≤
      (Fintype.card V : ℕ∞) * ((clawBound G - 1 : ℕ) : ℕ∞)

def claim_5 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (G.maxDegree : ℕ∞) * (pdOfGraph (K := K) G).unbotD ⊤ ≤
      (Fintype.card V : ℕ∞) * ((2 * G.maxDegree - 1 : ℕ) : ℕ∞)
noncomputable def cohDim {R : Type*} [CommRing R] (I : Ideal R) : ℕ :=
  sSup {i : ℕ | ¬ CategoryTheory.Limits.IsZero ((localCohomology I i).obj (ModuleCat.of R R))}

def SerreSk {R : Type*} [CommRing R] (k : ℕ) : Prop :=
  ∀ P : PrimeSpectrum R,
    min (k : ℕ∞) ((ringKrullDim (Localization.AtPrime P.asIdeal)).unbotD ⊤) ≤
      (IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal)).depth
        (ModuleCat.of (Localization.AtPrime P.asIdeal) (Localization.AtPrime P.asIdeal))

def claim_6 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (I : Ideal (MvPolynomial (Fin n) K)) (k : ℕ),
    2 ≤ k →
    IsSquarefreeMonomialIdeal I →
    I.height = 2 →
    SerreSk (R := MvPolynomial (Fin n) K ⧸ I) k →
    (cohDim I : ℕ∞) = (pdOfIdeal I).unbotD ⊤ ∧
    ∃ m : ℕ, pdOfIdeal I = m ∧
      (m : ℝ) ≤ Real.log (((n : ℝ) - 1) * Real.log (((k : ℝ) + 3) / 2) / (k : ℝ) +
        2 / ((k : ℝ) + 3)) / Real.log (((k : ℝ) + 3) / 2) + 3

end Audit.A7035
