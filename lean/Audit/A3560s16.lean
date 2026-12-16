import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s16

def edgeAdj {V E : Type} (src tgt : E → V) (S : Finset E) (a b : V) : Prop :=
  ∃ e ∈ S, (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a)

def connBy {V E : Type} (src tgt : E → V) (S : Finset E) (a b : V) : Prop :=
  Relation.ReflTransGen (edgeAdj src tgt S) a b

def isSpanningTree {V E : Type} [Fintype V] (src tgt : E → V) (S : Finset E) : Prop :=
  (∀ a b : V, connBy src tgt S a b) ∧ S.card + 1 = Fintype.card V

noncomputable def spanningTreeCount {V E : Type} [Fintype V] [Fintype E]
    (src tgt : E → V) : ℕ :=
  Nat.card { S : Finset E // isSpanningTree src tgt S }

def lapMatrix {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) : Matrix V V ℤ :=
  fun i j =>
    if i = j then
      ((Finset.univ.filter fun e => src e = i ∨ tgt e = i).card : ℤ)
    else
      -((Finset.univ.filter fun e =>
        (src e = i ∧ tgt e = j) ∨ (src e = j ∧ tgt e = i)).card : ℤ)

def reducedLap {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (i : V) :
    Matrix { v : V // v ≠ i } { v : V // v ≠ i } ℤ :=
  Matrix.submatrix (lapMatrix src tgt) Subtype.val Subtype.val

def claim_1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [Nonempty V] (src tgt : E → V),
    (∀ e : E, src e ≠ tgt e) →
    (∀ a b : V, connBy src tgt Finset.univ a b) →
    ∀ i : V,
      (spanningTreeCount src tgt : ℤ) =
        |Matrix.det (reducedLap src tgt i)|

end Audit.A3560s16
