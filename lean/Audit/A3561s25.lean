import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s25

universe u

/-- p is an associated prime of R/J via colon: p = (J : c) for some c ∉ J. -/
def colonAss {R : Type u} [CommRing R] (J : Ideal R) (p : Ideal R) : Prop :=
  p.IsPrime ∧ ∃ c : R, c ∉ J ∧ ∀ x : R, x ∈ p ↔ x * c ∈ J

/-- p is a minimal prime of I. -/
def minPrime {R : Type u} [CommRing R] (I : Ideal R) (p : Ideal R) : Prop :=
  p.IsPrime ∧ I ≤ p ∧ ∀ q : Ideal R, q.IsPrime → I ≤ q → q ≤ p → q = p

/-- The edge ideal of a graph G on vertex type V over a field K. -/
noncomputable def edgeIdeal {K : Type u} [Field K] {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Ideal (MvPolynomial V K) :=
  Ideal.span (Set.range (fun p : V × V =>
    if G.Adj p.1 p.2 then
      (MvPolynomial.X p.1 : MvPolynomial V K) * MvPolynomial.X p.2
    else 0))

/-- N is the index of stability of I. -/
def isIndexStab {R : Type u} [CommRing R] (I : Ideal R) (N : ℕ) : Prop :=
  0 < N ∧ ∀ t, N ≤ t → ∀ p, colonAss (I ^ t) p ↔ colonAss (I ^ N) p

/-- A cycle of length l given by an injective vertex labeling of ZMod l. -/
def isCycleOfLen {V : Type u} (G : SimpleGraph V) (l : ℕ) (f : ZMod l → V) : Prop :=
  3 ≤ l ∧ Function.Injective f ∧ ∀ i : ZMod l, G.Adj (f i) (f (i + 1))

def isOddCycleOfLen {V : Type u} (G : SimpleGraph V) (l : ℕ) (f : ZMod l → V) : Prop :=
  Odd l ∧ isCycleOfLen G l f

/-- The smallest odd cycle of G has length 2k+1. -/
def smallestOddCycle {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  (∃ f, isOddCycleOfLen G (2 * k + 1) f) ∧
    ∀ l, Odd l → (∃ g, isOddCycleOfLen G l g) → 2 * k + 1 ≤ l

/-- G has a unique odd cycle (up to vertex set). -/
def uniqueOddCycle {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (l : ℕ) (f : ZMod l → V),
    isOddCycleOfLen G l f ∧
    ∀ (m : ℕ) (g : ZMod m → V), isOddCycleOfLen G m g → Set.range g = Set.range f

def claim_1 : Prop :=
  ∀ (K : Type u) [Field K] (V : Type u) [Fintype V] [DecidableEq V],
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (s : Fin r → ℕ) (ι : Fin r → V)
    (Star : ℕ → Ideal (MvPolynomial V K) → Prop)
    (starDef : (ℕ → Ideal (MvPolynomial V K) → Prop) → Prop),
  starDef Star →
  (∀ j, 1 ≤ s j) →
  let I₁ : Ideal (MvPolynomial V K) :=
    Ideal.span (Set.range (fun j : Fin r =>
      (MvPolynomial.X (ι j) : MvPolynomial V K) ^ (s j : ℕ)))
  let I₂ : Ideal (MvPolynomial V K) := edgeIdeal G
  let I : Ideal (MvPolynomial V K) := I₁ ⊔ I₂
  G.Connected →
  ¬ G.IsBipartite →
  let s_leaves : ℕ :=
    Finset.card (Finset.univ.filter (fun v : V => G.degree v = 1))
  ∀ N : ℕ, isIndexStab I N →
    (∀ p : Ideal (MvPolynomial V K),
        colonAss (I ^ N) p ↔ minPrime I p ∨ Star N p) ∧
    (∀ k : ℕ, smallestOddCycle G k → N + k + s_leaves ≤ Fintype.card V) ∧
    (uniqueOddCycle G →
      (∀ t : ℕ, ∀ p : Ideal (MvPolynomial V K),
          colonAss (I ^ t) p ↔ minPrime I p ∨ Star t p) ∧
      (∀ t : ℕ, ∀ p : Ideal (MvPolynomial V K),
          colonAss (I ^ t) p → colonAss (I ^ (t + 1)) p)) ∧
    (∀ p : Ideal (MvPolynomial V K),
      colonAss (I ^ N) p →
      ∀ N₀ : ℕ, 0 < N₀ → Star N₀ p → (∀ m, m < N₀ → ¬ Star m p) →
        ∀ t, N₀ ≤ t → colonAss (I ^ t) p)

end Audit.A3561s25
