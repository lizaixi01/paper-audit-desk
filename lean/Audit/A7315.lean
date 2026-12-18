import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7315

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [Fintype G.edgeSet]

noncomputable def edgeTail (e : G.edgeSet) : V := (e : Sym2 V).out.1

noncomputable def edgeHead (e : G.edgeSet) : V := (e : Sym2 V).out.2

def IsCirculation (f : G.edgeSet → ℤ) : Prop :=
  ∀ v : V, (∑ e : G.edgeSet, if edgeTail e = v then f e else 0)
    = (∑ e : G.edgeSet, if edgeHead e = v then f e else 0)

def supp (f : G.edgeSet → ℤ) : Finset G.edgeSet := Finset.univ.filter (fun e => f e ≠ 0)

def incidentEdges (C : Finset G.edgeSet) (v : V) : Finset G.edgeSet :=
  C.filter (fun e => v ∈ (e : Sym2 V))

def IsCycleEdgeSet (C : Finset G.edgeSet) : Prop :=
  C.Nonempty ∧
  (∀ v : V, (incidentEdges C v).card = 0 ∨ (incidentEdges C v).card = 2) ∧
  (∀ u : V, (incidentEdges C u).card ≠ 0 →
    ∀ v : V, (incidentEdges C v).card ≠ 0 →
      Relation.ReflTransGen (fun x y : V => ∃ e ∈ C, x ∈ (e : Sym2 V) ∧ y ∈ (e : Sym2 V)) u v)

def IsCycleFlow (f : G.edgeSet → ℤ) : Prop := IsCirculation f ∧ IsCycleEdgeSet (supp f)

def IsUnitCycleFlow (f : G.edgeSet → ℤ) : Prop :=
  IsCycleFlow f ∧ ∀ e ∈ supp f, |f e| = 1

def Contains (f g : G.edgeSet → ℤ) : Prop :=
  ∀ e : G.edgeSet, |g e| ≤ |f e| ∧ ((0 ≤ g e ∧ 0 ≤ f e) ∨ (g e ≤ 0 ∧ f e ≤ 0))

def IsElementary (f : G.edgeSet → ℤ) : Prop :=
  IsCirculation f ∧ ¬ ∃ C : G.edgeSet → ℤ, IsUnitCycleFlow C ∧ Contains f (fun e => 2 * C e)

def HasCycleRank (r : ℕ) : Prop :=
  G.Connected ∧ (Fintype.card G.edgeSet : ℤ) - (Fintype.card V : ℤ) + 1 = (r : ℤ)

variable {B : SimpleGraph V} [Fintype B.edgeSet]
variable {R : Type} [Fintype R]

noncomputable def mTail (aT _aH : R → V) (x : B.edgeSet ⊕ R) : V :=
  match x with
  | Sum.inl e => (e : Sym2 V).out.1
  | Sum.inr a => aT a

noncomputable def mHead (_aT aH : R → V) (x : B.edgeSet ⊕ R) : V :=
  match x with
  | Sum.inl e => (e : Sym2 V).out.2
  | Sum.inr a => aH a

def IsCircMix (aT aH : R → V) (f : B.edgeSet ⊕ R → ℤ) : Prop :=
  ∀ v : V, (∑ x : B.edgeSet ⊕ R, if mTail aT aH x = v then f x else 0)
    = (∑ x : B.edgeSet ⊕ R, if mHead aT aH x = v then f x else 0)

def circCost (c : B.edgeSet ⊕ R → ℝ) (f : B.edgeSet ⊕ R → ℤ) : ℝ :=
  (∑ e : B.edgeSet, |(f (Sum.inl e) : ℝ)| * c (Sum.inl e))
    + (∑ a : R, (f (Sum.inr a) : ℝ) * c (Sum.inr a))

def IsMinCostCirc (aT aH : R → V) (c : B.edgeSet ⊕ R → ℝ) (f : B.edgeSet ⊕ R → ℤ) : Prop :=
  IsCircMix aT aH f ∧ (∀ a : R, f (Sum.inr a) = 1) ∧
  ∀ g : B.edgeSet ⊕ R → ℤ, IsCircMix aT aH g → (∀ a : R, g (Sum.inr a) = 1) →
    circCost c f ≤ circCost c g

noncomputable def tTail (aT _aH : R → V) (x : (B.edgeSet × Bool) ⊕ R) : V :=
  match x with
  | Sum.inl (e, true) => (e : Sym2 V).out.1
  | Sum.inl (e, false) => (e : Sym2 V).out.2
  | Sum.inr a => aT a

noncomputable def tHead (_aT aH : R → V) (x : (B.edgeSet × Bool) ⊕ R) : V :=
  match x with
  | Sum.inl (e, true) => (e : Sym2 V).out.2
  | Sum.inl (e, false) => (e : Sym2 V).out.1
  | Sum.inr a => aH a

def IsTour (aT aH : R → V) (u : (B.edgeSet × Bool) ⊕ R → ℕ) : Prop :=
  (∀ a : R, u (Sum.inr a) = 1) ∧
  (∀ v : V, (∑ x : (B.edgeSet × Bool) ⊕ R, if tHead aT aH x = v then u x else 0)
    = (∑ x : (B.edgeSet × Bool) ⊕ R, if tTail aT aH x = v then u x else 0)) ∧
  (∀ v w : V,
    (∃ x : (B.edgeSet × Bool) ⊕ R, 0 < u x ∧ (tTail aT aH x = v ∨ tHead aT aH x = v)) →
    (∃ x : (B.edgeSet × Bool) ⊕ R, 0 < u x ∧ (tTail aT aH x = w ∨ tHead aT aH x = w)) →
    Relation.ReflTransGen (fun p q : V => ∃ x : (B.edgeSet × Bool) ⊕ R, 0 < u x ∧
      ((tTail aT aH x = p ∧ tHead aT aH x = q) ∨ (tTail aT aH x = q ∧ tHead aT aH x = p))) v w)

def netFlow (u : (B.edgeSet × Bool) ⊕ R → ℕ) : B.edgeSet → ℤ :=
  fun e => (u (Sum.inl (e, true)) : ℤ) - (u (Sum.inl (e, false)) : ℤ)

def tourCost (c : B.edgeSet ⊕ R → ℝ) (u : (B.edgeSet × Bool) ⊕ R → ℕ) : ℝ :=
  (∑ e : B.edgeSet, ((u (Sum.inl (e, true)) : ℝ) + (u (Sum.inl (e, false)) : ℝ)) * c (Sum.inl e))
    + (∑ a : R, (u (Sum.inr a) : ℝ) * c (Sum.inr a))

def IsMinCostTour (aT aH : R → V) (c : B.edgeSet ⊕ R → ℝ) (u : (B.edgeSet × Bool) ⊕ R → ℕ) : Prop :=
  IsTour aT aH u ∧ ∀ u2 : (B.edgeSet × Bool) ⊕ R → ℕ, IsTour aT aH u2 → tourCost c u ≤ tourCost c u2

def InClass (aT aH : R → V) (g : B.edgeSet ⊕ R → ℤ) (u : (B.edgeSet × Bool) ⊕ R → ℕ) : Prop :=
  IsTour aT aH u ∧ (∀ e : B.edgeSet, netFlow u e = g (Sum.inl e)) ∧ (∀ a : R, g (Sum.inr a) = 1)

/-- 定理 3.1 -/
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (B : SimpleGraph V) [Fintype B.edgeSet]
    (R : Type) [Fintype R] (aT aH : R → V) (c : B.edgeSet ⊕ R → ℝ),
    (∀ x, 0 < c x) →
    (∃ u : (B.edgeSet × Bool) ⊕ R → ℕ, IsTour aT aH u) →
    ∀ f : B.edgeSet ⊕ R → ℤ, IsMinCostCirc aT aH c f →
      ∃ g : B.edgeSet ⊕ R → ℤ,
        IsCircMix aT aH g ∧ (∀ a : R, g (Sum.inr a) = 1) ∧
        (∃ u : (B.edgeSet × Bool) ⊕ R → ℕ, IsMinCostTour aT aH c u ∧ InClass aT aH g u) ∧
        IsElementary (G := B) (fun e : B.edgeSet => g (Sum.inl e) - f (Sum.inl e))

/-- 命题 3.2 -/
def claim_2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] (r : ℕ),
    HasCycleRank (G := G) r →
    ∀ f : G.edgeSet → ℤ, (∀ e, 0 ≤ f e) → IsCirculation f →
      ∃ (lam : Fin r → ℤ) (C : Fin r → G.edgeSet → ℤ),
        (∀ i, 0 ≤ lam i) ∧ (∀ i, IsCycleFlow (C i) ∧ ∀ e, 0 ≤ C i e) ∧
        f = ∑ i : Fin r, lam i • C i

/-- 命题 3.3 -/
def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] (r : ℕ),
    HasCycleRank (G := G) r →
    ∀ f : G.edgeSet → ℤ, IsElementary f → ∀ e : G.edgeSet, |f e| ≤ (r : ℤ)

end Audit.A7315
