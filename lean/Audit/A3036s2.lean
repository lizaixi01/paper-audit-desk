import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3036s2

abbrev triEdgeType {V : Type} (R : V → V → Prop) : Type :=
  {e : Sym2 V // ∃ u v : V, R u v ∧ e = Sym2.mk u v}

def pairIncident {V : Type} (v : V) (e : Sym2 V) : Prop :=
  ∃ w : V, e = Sym2.mk v w

def triangulateRelation {V : Type} (R : V → V → Prop)
    (x y : V ⊕ triEdgeType R) : Prop :=
  match x, y with
  | Sum.inl u, Sum.inl v => R u v
  | Sum.inl u, Sum.inr e => pairIncident u e.1
  | Sum.inr e, Sum.inl u => pairIncident u e.1
  | Sum.inr _, Sum.inr _ => False

def TriStage {V : Type} (G : SimpleGraph V)
    (n : ℕ) : Σ W : Type, W → W → Prop :=
  Nat.rec (motive := fun _ => Σ W : Type, W → W → Prop)
    ⟨V, G.Adj⟩
    (fun _ S => ⟨S.1 ⊕ triEdgeType S.2, triangulateRelation S.2⟩)
    n

abbrev TriVertex {V : Type} (G : SimpleGraph V) (n : ℕ) : Type :=
  (TriStage G n).1

def triAdj {V : Type} (G : SimpleGraph V) (n : ℕ) :
    TriVertex G n → TriVertex G n → Prop :=
  (TriStage G n).2

noncomputable def relationDegree {V : Type} [Fintype V]
    (R : V → V → Prop) (v : V) : ℕ :=
  letI := Classical.decRel R
  (Finset.univ.filter (fun (w : V) => R v w)).card

noncomputable def symTransition {V : Type} [Fintype V]
    (R : V → V → Prop) : Matrix V V ℝ :=
  letI := Classical.decEq V
  letI := Classical.decRel R
  Matrix.of (fun (i j : V) =>
    if R i j then
      (1 : ℝ) / Real.sqrt ((relationDegree R i : ℝ) * (relationDegree R j : ℝ))
    else 0)

noncomputable def normalizedLaplacian {V : Type} [Fintype V]
    (R : V → V → Prop) : Matrix V V ℝ :=
  letI := Classical.decEq V
  (1 : Matrix V V ℝ) - symTransition R

def matrixEigenvalue {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (a : ℝ) : Prop :=
  ∃ v : V → ℝ, v ≠ 0 ∧ Matrix.mulVec M v = a • v

noncomputable def eigMultiplicity {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (a : ℝ) : ℕ :=
  Polynomial.rootMultiplicity a (Matrix.charpoly M)

noncomputable def triEdgeFintype {V : Type} [Fintype V]
    (R : V → V → Prop) : Fintype (triEdgeType R) :=
  letI := Classical.decEq V
  letI : DecidablePred (fun e : Sym2 V =>
      ∃ u v : V, R u v ∧ e = Sym2.mk u v) :=
    Classical.decPred (fun e : Sym2 V =>
      ∃ u v : V, R u v ∧ e = Sym2.mk u v)
  inferInstance

noncomputable def triFintype {V : Type} [Fintype V]
    (G : SimpleGraph V) (n : ℕ) : Fintype (TriVertex G n) :=
  Nat.rec (motive := fun k => Fintype (TriVertex G k))
    (inferInstanceAs (Fintype V))
    (fun k fk =>
      letI : Fintype (TriVertex G k) := fk
      letI : Fintype (triEdgeType (triAdj G k)) :=
        triEdgeFintype (triAdj G k)
      inferInstanceAs
        (Fintype (TriVertex G k ⊕ triEdgeType (triAdj G k))))
    n

noncomputable instance triVertexFintype {V : Type} [Fintype V]
    (G : SimpleGraph V) (n : ℕ) : Fintype (TriVertex G n) :=
  triFintype G n

noncomputable instance triVertexDecEq {V : Type}
    (G : SimpleGraph V) (n : ℕ) : DecidableEq (TriVertex G n) :=
  Classical.decEq (TriVertex G n)

def graphConnected {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen G.Adj u v

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    graphConnected G →
    2 ≤ Fintype.card V →
    ∀ (n : ℕ), 0 < n →
    ∀ (a : ℝ),
      matrixEigenvalue (normalizedLaplacian (triAdj G (n - 1))) a →
      a ≠ 2 →
      matrixEigenvalue (normalizedLaplacian (triAdj G n)) (a / 2) ∧
      eigMultiplicity (normalizedLaplacian (triAdj G n)) (a / 2) =
        eigMultiplicity (normalizedLaplacian (triAdj G (n - 1))) a

end Audit.A3036s2
