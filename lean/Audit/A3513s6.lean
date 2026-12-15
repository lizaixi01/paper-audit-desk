import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3513s6

open scoped Classical

noncomputable def nbrSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) : Finset V :=
  G.neighborFinset v

noncomputable def nTwoSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun z => z ≠ v ∧ ¬ G.Adj v z ∧ ∃ u, G.Adj v u ∧ G.Adj u z)

noncomputable def fEdges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) : ℕ :=
  (((nbrSet G v) ×ˢ (nTwoSet G v)).filter (fun p => G.Adj p.1 p.2)).card

noncomputable def qSix {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) : ℕ :=
  ((nTwoSet G v).filter (fun z => G.degree z < 6)).card

noncomputable def kCnt {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) (i : ℕ) : ℕ :=
  ((nbrSet G v).filter (fun u => G.degree u = i)).card

noncomputable def outNbrs {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v u : V) : Finset V :=
  (nbrSet G u).filter (fun z => z ≠ v ∧ ¬ G.Adj v z)

noncomputable def outerDeg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v u : V) : ℕ :=
  (outNbrs G v u).card

noncomputable def nStar {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) : Finset V :=
  (nbrSet G v).filter (fun u => outerDeg G v u = 1)

noncomputable def sgSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun z => ∃ u, u ∈ nbrSet G v ∧ outerDeg G v u = 1 ∧ z ∈ outNbrs G v u)

noncomputable def unconfined {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) : Prop :=
  (∃ u ∈ nbrSet G v, outerDeg G v u = 0) ∨
  ∃ z₁ ∈ sgSet G v, ∃ z₂ ∈ sgSet G v, z₁ ≠ z₂ ∧ G.Adj z₁ z₂

noncomputable def isCliqueOn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b

noncomputable def inTwoCliques {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) (s t : ℕ) : Prop :=
  ∃ C₁ C₂ : Finset V, C₁.card = s ∧ C₂.card = t ∧ v ∈ C₁ ∧ v ∈ C₂ ∧
    isCliqueOn G C₁ ∧ isCliqueOn G C₂ ∧ (C₁ ∩ C₂).card ≤ 1

noncomputable def connectedIn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (H : Finset V) (v w : V) : Prop :=
  v ∈ H ∧ w ∈ H ∧
    Relation.ReflTransGen (fun a b => a ∈ H ∧ b ∈ H ∧ G.Adj a b) v w

noncomputable def isComponent {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (H : Finset V) : Prop :=
  H.Nonempty ∧ (∀ v ∈ H, ∀ u, G.Adj v u → u ∈ H) ∧
  ∀ v ∈ H, ∀ w ∈ H, connectedIn G H v w

noncomputable def isBadComponent {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (H : Finset V) : Prop :=
  isComponent G H ∧
    ((∀ v ∈ H, G.degree v = 6 ∧ inTwoCliques G v 4 4) ∨
     (∀ v ∈ H, G.degree v = 7 ∧ inTwoCliques G v 4 5) ∨
     (∀ v ∈ H, G.degree v = 8 ∧ inTwoCliques G v 5 5))

noncomputable def noCompleteKIndep {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ (k : ℕ), k = 1 ∨ k = 2 →
    ∀ A : Finset V, ¬ (A.card = k ∧ ∀ v ∈ A, G.degree v = k + 1 ∧ ∀ w ∈ A, nbrSet G v = nbrSet G w)

noncomputable def isReduced {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  (∀ v, ¬ unconfined G v) ∧ noCompleteKIndep G ∧ ∀ H : Finset V, ¬ isBadComponent G H

noncomputable def shortEdge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (θ : ℕ) (v v' : V) : Prop :=
  G.Adj v v' ∧
  ((θ = 6 ∧ G.degree v = 6 ∧ (G.degree v' = 5 ∨ G.degree v' = 6) ∧
      3 ≤ (nbrSet G v ∩ nbrSet G v').card) ∨
   ((θ = 7 ∨ θ = 8) ∧ G.degree v = θ ∧ G.degree v' = θ ∧
      4 ≤ (nbrSet G v ∩ nbrSet G v').card))

noncomputable def opt6 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) : Prop :=
  (1 ≤ kCnt G v 3 ∨ kCnt G v 6 ≤ 3) ∨
  (kCnt G v 6 = 4 ∧ kCnt G v 5 ≤ 1) ∨
  (kCnt G v 6 = 4 ∧ kCnt G v 5 = 2 ∧
    17 ≤ fEdges G v + (fEdges G v - (nTwoSet G v).card) + qSix G v) ∨
  (kCnt G v 6 = 5 ∧ kCnt G v 4 = 1 ∧
    18 ≤ fEdges G v + (fEdges G v - (nTwoSet G v).card) + qSix G v) ∨
  (kCnt G v 6 = 5 ∧ kCnt G v 5 = 1 ∧
    19 ≤ fEdges G v + (fEdges G v - (nTwoSet G v).card) + qSix G v) ∨
  (kCnt G v 6 = 6 ∧
    22 ≤ fEdges G v + (fEdges G v - (nTwoSet G v).card) + qSix G v)

noncomputable def opt7 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) : Prop :=
  (nStar G v).Nonempty ∨
  (kCnt G v 7 ≤ 5) ∨
  (kCnt G v 7 = 6 ∧
    fEdges G v + (fEdges G v - (nTwoSet G v).card) ≥ 22 - 2 * kCnt G v 3 - kCnt G v 4) ∨
  (kCnt G v 7 = 7 ∧ fEdges G v + (fEdges G v - (nTwoSet G v).card) ≥ 26)

noncomputable def opt8 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) : Prop :=
  (kCnt G v 8 ≤ 7) ∨
  (kCnt G v 8 = 8 ∧ fEdges G v + (fEdges G v - (nTwoSet G v).card) ≥ 36)

noncomputable def isOptimal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (θ : ℕ) (v : V) : Prop :=
  G.degree v = θ ∧
  ((θ = 6 ∧ opt6 G v) ∨ (θ = 7 ∧ opt7 G v) ∨ (θ = 8 ∧ opt8 G v))

noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (θ : ℕ),
    (θ = 6 ∨ θ = 7 ∨ θ = 8) →
    isReduced G →
    (∀ v, G.degree v ≤ θ) →
    (∃ v, G.degree v = θ) →
    (∀ v v', ¬ shortEdge G θ v v') →
    ∃ v, isOptimal G θ v

end Audit.A3513s6
