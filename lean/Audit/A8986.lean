import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8986

noncomputable def degree {V : Type} (G : SimpleGraph V) (x : V) : ℕ := (G.neighborSet x).ncard

def regular {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop := ∀ x, degree G x = d

def fewCycles {V : Type} (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ H.IsAcyclic ∧
    (G.edgeSet \ H.edgeSet).Finite ∧ (G.edgeSet \ H.edgeSet).ncard ≤ w

def keepVertices {V : Type} (G : SimpleGraph V) (U : Set V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => x ∈ U ∧ y ∈ U ∧ G.Adj x y

def deleteInternal {V : Type} (G : SimpleGraph V) (T : Set V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => G.Adj x y ∧ ¬ (x ∈ T ∧ y ∈ T)

def ballV {V : Type} (G : SimpleGraph V) (o : V) (r : ℕ) : Set V :=
  {v | G.edist o v ≤ r}

def layer {V : Type} (G : SimpleGraph V) (o : V) (r : ℕ) : Set V :=
  {v | G.edist o v = r}

def boundaryE {V : Type} (G : SimpleGraph V) (T : Set V) : Set (V × V) :=
  {e | G.Adj e.1 e.2 ∧ e.1 ∈ T ∧ e.2 ∉ T}

def closeBy {V : Type} (G : SimpleGraph V) (x y : V) (R : ℕ) : Prop :=
  2 * G.edist x y ≤ R

noncomputable def claim_1 : Prop :=
  ∀ (n d w R l : ℕ) (G : SimpleGraph (Fin n)) (o : Fin n),
    0 < l → 2 * l < R → regular G d →
    fewCycles (SimpleGraph.fromRel fun x y =>
      x ∈ ballV G o R ∧ y ∈ ballV G o R ∧ G.Adj x y) w →
    let T := ballV G o l
    let B := boundaryE G T
    ({e ∈ B | ∃ f ∈ B, f ≠ e ∧
      closeBy (keepVertices G Tᶜ) e.2 f.2 R}).ncard ≤ 2 * w ∧
    (∀ x ∉ T, ({e ∈ B | closeBy (keepVertices G Tᶜ) x e.2 R}).ncard ≤ w + 1) ∧
    (∀ x ∉ T, ({v ∈ layer G o l | closeBy (deleteInternal G T) x v R}).ncard ≤ w + 1)

end Audit.A8986
