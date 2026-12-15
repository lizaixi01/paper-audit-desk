import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s12

def AdjVia {V E : Type} [DecidableEq V] (e1 e2 : E → V) (S : Finset E) (u v : V) : Prop :=
  ∃ e ∈ S, (e1 e = u ∧ e2 e = v) ∨ (e1 e = v ∧ e2 e = u)

def ConnectedViaPair {V E : Type} [DecidableEq V] (e1 e2 : E → V) (S : Finset E) (u v : V) : Prop :=
  Relation.ReflTransGen (AdjVia e1 e2 S) u v

def ConnectedVia {V E : Type} [DecidableEq V] (e1 e2 : E → V) (S : Finset E) : Prop :=
  ∀ u v : V, ConnectedViaPair e1 e2 S u v

def IsGraph {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (e1 e2 : E → V) : Prop :=
  (∀ e : E, e1 e ≠ e2 e) ∧ ConnectedVia e1 e2 Finset.univ

def IsSpanningTree {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (e1 e2 : E → V) (T : Finset E) : Prop :=
  ConnectedVia e1 e2 T ∧ T.card + 1 = Fintype.card V ∧ ∀ e ∈ T, ¬ ConnectedViaPair e1 e2 (T.erase e) (e1 e) (e2 e)

def Outdeg {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E] (e1 e2 : E → V) (A : Finset V) (v : V) : ℤ :=
  ((Finset.univ.filter fun e => (e1 e = v ∧ e2 e ∉ A) ∨ (e2 e = v ∧ e1 e ∉ A)).card : ℤ)

def Deg {V : Type} [Fintype V] (D : V → ℤ) : ℤ :=
  ∑ v : V, D v

def IsQReduced {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (e1 e2 : E → V) (q : V) (D : V → ℤ) : Prop :=
  (∀ v : V, v ≠ q → 0 ≤ D v) ∧ ∀ A : Finset V, A.Nonempty → (∀ v ∈ A, v ≠ q) → ∃ v ∈ A, D v < Outdeg e1 e2 A v

def IncidentCount {V E : Type} [DecidableEq V] [DecidableEq E] (e1 e2 : E → V) (R : Finset E) (v : V) : ℤ :=
  ((R.filter fun e => e1 e = v ∨ e2 e = v).card : ℤ)

def EligibleEdges {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E] (e1 e2 : E → V) (X : Finset V) (R : Finset E) : Finset E :=
  Finset.univ.filter fun e => e ∉ R ∧ ((e1 e ∈ X ∧ e2 e ∉ X) ∨ (e2 e ∈ X ∧ e1 e ∉ X))

def OutsideVertex {V : Type} [DecidableEq V] (X : Finset V) {E : Type} (e1 e2 : E → V) (e : E) : V :=
  if e2 e ∈ X then e1 e else e2 e

def Alg2Iter {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [LinearOrder E] (e1 e2 : E → V) (D : V → ℤ) : ℕ → Finset V → Finset E → Finset E → Finset V × Finset E × Finset E
  | 0, X, R, T => (X, R, T)
  | n + 1, X, R, T =>
      if X = Finset.univ then (X, R, T)
      else if h : EligibleEdges e1 e2 X R = ∅ then (X, R, T)
      else
        let f := (EligibleEdges e1 e2 X R).min' (Finset.nonempty_iff_ne_empty.mpr h)
        let v := OutsideVertex X e1 e2 f
        if D v = IncidentCount e1 e2 R v then Alg2Iter e1 e2 D n (insert v X) (insert f R) (insert f T)
        else Alg2Iter e1 e2 D n X (insert f R) T

def Alg2 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [LinearOrder E] (e1 e2 : E → V) (q : V) (D : V → ℤ) : Finset E × Finset E × Finset E × Finset E :=
  let r := Alg2Iter e1 e2 D (Fintype.card E) {q} ∅ ∅
  (r.2.2, r.2.1, Finset.univ \ r.2.1, r.2.1 \ r.2.2)

def Alg3Iter {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [LinearOrder E] (e1 e2 : E → V) (Tgiven : Finset E) : ℕ → Finset V → Finset E → (V → ℤ) → Finset V × Finset E × (V → ℤ)
  | 0, X, R, a => (X, R, a)
  | n + 1, X, R, a =>
      if X = Finset.univ then (X, R, a)
      else if h : EligibleEdges e1 e2 X R = ∅ then (X, R, a)
      else
        let f := (EligibleEdges e1 e2 X R).min' (Finset.nonempty_iff_ne_empty.mpr h)
        let v := OutsideVertex X e1 e2 f
        if f ∈ Tgiven then Alg3Iter e1 e2 Tgiven n (insert v X) (insert f R) (Function.update a v (IncidentCount e1 e2 R v))
        else Alg3Iter e1 e2 Tgiven n X (insert f R) a

def Alg3 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [LinearOrder E] (e1 e2 : E → V) (q : V) (d : ℤ) (Tgiven : Finset E) : (V → ℤ) × Finset E × Finset E × Finset E :=
  let r := Alg3Iter e1 e2 Tgiven (Fintype.card E) {q} ∅ (fun _ => 0)
  let afinal := Function.update r.2.2 q (d - ∑ v ∈ Finset.univ.filter (fun v => v ≠ q), r.2.2 v)
  (afinal, r.2.1, Finset.univ \ r.2.1, r.2.1 \ Tgiven)

def ActiveEdge {V E : Type} [DecidableEq V] [DecidableEq E] [LinearOrder E] (e1 e2 : E → V) (T : Finset E) (e : E) : Prop :=
  e ∉ T ∧ ∀ f ∈ T, e < f → ConnectedViaPair e1 e2 (T.erase f) (e1 e) (e2 e)

noncomputable def ActiveSet {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E] [LinearOrder E] (e1 e2 : E → V) (T : Finset E) : Finset E := by
  classical
  exact Finset.univ.filter fun e => ActiveEdge e1 e2 T e

noncomputable def PassiveSet {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E] [LinearOrder E] (e1 e2 : E → V) (T : Finset E) : Finset E := by
  classical
  exact Finset.univ.filter fun e => e ∉ T ∧ ¬ ActiveEdge e1 e2 T e

def claim_1 : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [LinearOrder E] [Nonempty V]
    (e1 e2 : E → V), IsGraph e1 e2 →
    ∀ (q : V) (d : ℤ) (D : V → ℤ) (T : Finset E),
      ((IsQReduced e1 e2 q D ∧ Deg D = d → IsSpanningTree e1 e2 (Alg2 e1 e2 q D).1)
      ∧ (IsSpanningTree e1 e2 T → IsQReduced e1 e2 q (Alg3 e1 e2 q d T).1 ∧ Deg (Alg3 e1 e2 q d T).1 = d)
      ∧ ((IsSpanningTree e1 e2 T → (Alg2 e1 e2 q (Alg3 e1 e2 q d T).1).1 = T)
        ∧ (IsQReduced e1 e2 q D ∧ Deg D = d → (Alg3 e1 e2 q d (Alg2 e1 e2 q D).1).1 = D))
      ∧ ((∀ D' : V → ℤ, IsQReduced e1 e2 q D' ∧ Deg D' = d → (Alg2 e1 e2 q D').2.1 = (Alg3 e1 e2 q d (Alg2 e1 e2 q D').1).2.1)
        ∧ (∀ T' : Finset E, IsSpanningTree e1 e2 T' → (Alg3 e1 e2 q d T').2.1 = (Alg2 e1 e2 q (Alg3 e1 e2 q d T').1).2.1))
      ∧ ((∀ D' : V → ℤ, IsQReduced e1 e2 q D' ∧ Deg D' = d →
          ActiveSet e1 e2 (Alg2 e1 e2 q D').1 = (Alg2 e1 e2 q D').2.2.1 ∧ PassiveSet e1 e2 (Alg2 e1 e2 q D').1 = (Alg2 e1 e2 q D').2.2.2 ∧ Finset.univ \ (Alg2 e1 e2 q D').2.1 = (Alg2 e1 e2 q D').2.2.1 ∧ (Alg2 e1 e2 q D').2.1 \ (Alg2 e1 e2 q D').1 = (Alg2 e1 e2 q D').2.2.2)
        ∧ (∀ T' : Finset E, IsSpanningTree e1 e2 T' →
          ActiveSet e1 e2 T' = (Alg3 e1 e2 q d T').2.2.1 ∧ PassiveSet e1 e2 T' = (Alg3 e1 e2 q d T').2.2.2 ∧ Finset.univ \ (Alg3 e1 e2 q d T').2.1 = (Alg3 e1 e2 q d T').2.2.1 ∧ (Alg3 e1 e2 q d T').2.1 \ T' = (Alg3 e1 e2 q d T').2.2.2))
      ∧ ((∀ T' : Finset E, IsSpanningTree e1 e2 T' →
          (∑ v ∈ Finset.univ.filter (fun v => v ≠ q), (Alg3 e1 e2 q d T').1 v) = ((Fintype.card E : ℤ) - (Fintype.card V : ℤ) + 1) - ((ActiveSet e1 e2 T').card : ℤ)
          ∧ (Alg3 e1 e2 q d T').1 q = d - ((Fintype.card E : ℤ) - (Fintype.card V : ℤ) + 1) + ((ActiveSet e1 e2 T').card : ℤ))
        ∧ (∀ D' : V → ℤ, IsQReduced e1 e2 q D' ∧ Deg D' = d →
          (∑ v ∈ Finset.univ.filter (fun v => v ≠ q), D' v) = ((Fintype.card E : ℤ) - (Fintype.card V : ℤ) + 1) - ((ActiveSet e1 e2 (Alg2 e1 e2 q D').1).card : ℤ)
          ∧ D' q = d - ((Fintype.card E : ℤ) - (Fintype.card V : ℤ) + 1) + ((ActiveSet e1 e2 (Alg2 e1 e2 q D').1).card : ℤ))))

end Audit.A3560s12
