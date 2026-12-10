import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

namespace Audit.A1773

abbrev FourPartVertex := Fin 8

abbrev fourPartAdjacent (a b : FourPartVertex) : Prop := a.val/2 ≠ b.val/2

def fourPartEdges : Nat :=
  ((Finset.univ : Finset (FourPartVertex × FourPartVertex)).filter
    (fun p => p.1 < p.2 ∧ fourPartAdjacent p.1 p.2)).card

def deletionMissingEdges (a : FourPartVertex) : Nat :=
  ((Finset.univ : Finset (FourPartVertex × FourPartVertex)).filter
    (fun p => p.1 < p.2 ∧ p.1 ≠ a ∧ p.2 ≠ a ∧ ¬ fourPartAdjacent p.1 p.2)).card

abbrev contractedAdjacency (a b u w : FourPartVertex) : Prop :=
  fourPartAdjacent u w ∨ (u = a ∧ fourPartAdjacent b w) ∨
    (w = a ∧ fourPartAdjacent u b)

def contractionMissingEdges (a b : FourPartVertex) : Nat :=
  ((Finset.univ : Finset (FourPartVertex × FourPartVertex)).filter
    (fun p => p.1 < p.2 ∧ p.1 ≠ b ∧ p.2 ≠ b ∧ ¬ contractedAdjacency a b p.1 p.2)).card

def claim_1 : Prop :=
  fourPartEdges = 24 ∧
    (∀ a, deletionMissingEdges a = 3) ∧
    (∀ a b, fourPartAdjacent a b → contractionMissingEdges a b = 2)

def claim_2 : Prop :=
  ∀ removed : Finset FourPartVertex, removed.card < 6 →
    ∀ a b : FourPartVertex, a ∉ removed → b ∉ removed →
      a = b ∨ fourPartAdjacent a b ∨
        ∃ c : FourPartVertex, c ∉ removed ∧ fourPartAdjacent a c ∧ fourPartAdjacent c b

end Audit.A1773
