import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Basic

set_option autoImplicit false

namespace Audit.A1857

abbrev Swap (n : Nat) := Fin n × Fin n

def swapped {n : Nat} (assignment : Fin n → Fin n) (step : Swap n) (v : Fin n) : Fin n :=
  if v = step.1 then assignment step.2
  else if v = step.2 then assignment step.1 else assignment v

def legal {n : Nat} : List (Swap n) → Prop
  | [] => True
  | step::rest =>
    step.1 ∉ rest.map Prod.fst ∧ step.2 ∉ rest.map Prod.fst ∧ legal rest

def shuffle {n : Nat} (assignment : Fin n → Fin n) (steps : List (Swap n)) : Fin n → Fin n :=
  steps.foldl (fun p s => swapped p s) assignment

def claim_1 : Prop :=
  ∀ (n : Nat) (π : Fin n ≃ Fin n) (steps : List (Swap n)) (event : List (Swap n)),
    legal steps →
    (∀ p ∈ event, p.1 ∉ steps.map Prod.fst ∧
      ∀ x ∈ steps.map Prod.fst, π x ≠ p.2) →
    (∀ p ∈ event, shuffle π steps p.1 = p.2) →
    (∀ p ∈ event, π p.1 = p.2)

def onlyEdge : Nat × Nat := (0,1)

def perfectPair : Finset (Nat × Nat) := {onlyEdge}

def availableAfterPins (m a : Finset (Nat × Nat)) : Finset (Nat × Nat) := m \ a

def claim_2 : Prop :=
  perfectPair.Nonempty → perfectPair ⊆ perfectPair →
    (availableAfterPins perfectPair perfectPair).Nonempty

end Audit.A1857
