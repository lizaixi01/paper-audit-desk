import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s22

def PaperTree {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E] : Prop :=
  0 < Fintype.card V ∧
  (∀ v : V, ¬ E v v) ∧
  (∀ u v : V, E u v → E v u) ∧
  (∀ u v : V, Relation.ReflTransGen E u v) ∧
  (Finset.univ.filter (fun p : V × V => E p.1 p.2)).card =
    2 * (Fintype.card V - 1)

def PaperSigning {V : Type} (E : V → V → Prop) (σ : V → V → ℝ) : Prop :=
  (∀ u v : V, E u v → σ u v = 1 ∨ σ u v = -1) ∧
  (∀ u v : V, E u v → σ u v = σ v u)

def PaperSignedAdj {V : Type} (E : V → V → Prop) [DecidableRel E]
    (σ : V → V → ℝ) : Matrix V V ℝ :=
  fun u v => if E u v then σ u v else 0

def PaperUnsignedAdj {V : Type} (E : V → V → Prop) [DecidableRel E] :
    Matrix V V ℝ :=
  fun u v => if E u v then (1 : ℝ) else 0

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E] (σ : V → V → ℝ),
    PaperTree E →
    PaperSigning E σ →
    Matrix.charpoly (PaperSignedAdj E σ) =
      Matrix.charpoly (PaperUnsignedAdj E)

end Audit.A3636s22
