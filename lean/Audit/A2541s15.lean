import Mathlib

set_option autoImplicit false

namespace Audit.A2541s15

inductive CLit (α : Type) where
| pos (x : α) : CLit α
| neg (x : α) : CLit α
def IsTauCNF {α : Type} (t : CLit α → Option Bool) : Prop :=
  (∀ x v, t (CLit.pos x) = some v ↔ t (CLit.neg x) = some (Bool.not v)) ∧
    (∃ S : Set (CLit α), Set.Finite S ∧ ∀ l, t l ≠ none → l ∈ S)
def SatisfiesClauseCNF {α : Type} (t : CLit α → Option Bool) (C : Set (CLit α)) : Prop :=
  ∃ l ∈ C, t l = some true
def SatisfiesFormulaCNF {α : Type} (t : CLit α → Option Bool) (F : Set (Set (CLit α))) : Prop :=
  ∀ C ∈ F, SatisfiesClauseCNF t C
def SatisfiableCNF {α : Type} (F : Set (Set (CLit α))) : Prop :=
  ∃ t, IsTauCNF t ∧ SatisfiesFormulaCNF t F
def LogicallyImpliesCNF {α : Type} (F F' : Set (Set (CLit α))) : Prop :=
  ∀ t : CLit α → Option Bool, IsTauCNF t → SatisfiesFormulaCNF t F → SatisfiesFormulaCNF t F'
def SatPreservingCNF {α : Type} (F F' : Set (Set (CLit α))) : Prop :=
  ¬ SatisfiableCNF F ∨ (SatisfiableCNF F ∧ SatisfiableCNF F')
def UnsatPreservingCNF {α : Type} (F F' : Set (Set (CLit α))) : Prop :=
  SatisfiableCNF F ∨ (¬ SatisfiableCNF F ∧ ¬ SatisfiableCNF F')
def SatisfiabilityEquivalentCNF {α : Type} (F F' : Set (Set (CLit α))) : Prop :=
  (SatisfiableCNF F ∧ SatisfiableCNF F') ∨ (¬ SatisfiableCNF F ∧ ¬ SatisfiableCNF F')
def claim_1 : Prop :=
  ∀ (α : Type) (F F' : Set (Set (CLit α))),
    ((∅ : Set (CLit α)) ∈ F → ¬ SatisfiableCNF F) ∧
    (LogicallyImpliesCNF F F' ↔ ∀ t : CLit α → Option Bool, IsTauCNF t → SatisfiesFormulaCNF t F → SatisfiesFormulaCNF t F') ∧
    (SatPreservingCNF F F' ↔ (¬ SatisfiableCNF F ∨ (SatisfiableCNF F ∧ SatisfiableCNF F'))) ∧
    (UnsatPreservingCNF F F' ↔ (SatisfiableCNF F ∨ (¬ SatisfiableCNF F ∧ ¬ SatisfiableCNF F'))) ∧
    (SatisfiabilityEquivalentCNF F F' ↔ ((SatisfiableCNF F ∧ SatisfiableCNF F') ∨ (¬ SatisfiableCNF F ∧ ¬ SatisfiableCNF F'))) ∧
    (SatisfiabilityEquivalentCNF F F' ↔ (SatPreservingCNF F F' ∧ UnsatPreservingCNF F F')) ∧
    (LogicallyImpliesCNF F F' → SatPreservingCNF F F') ∧
    (SatPreservingCNF F F' ↔ UnsatPreservingCNF F' F) ∧
    (∀ C : Set (CLit α), UnsatPreservingCNF F (insert C F)) ∧
    (∀ C : Set (CLit α), C ∈ F → SatPreservingCNF F (F \ {C}))

end Audit.A2541s15
