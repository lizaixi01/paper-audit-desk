import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s9

def indSet {V : Type} [DecidableEq V] (S : Finset V) : Finset V → ℝ :=
  fun T => if T = S then 1 else 0

def tSet {V : Type} [DecidableEq V] (A B : Finset V) : Finset V → ℝ :=
  indSet (A ∪ B) - indSet A - indSet B + indSet (A ∩ B)

def spannedEdges {V : Type} [DecidableEq V] (E : Finset (Finset V)) (X : Finset V) : Finset (Finset V) :=
  E.filter (fun e => e ⊆ X)

def degSpanned {V : Type} [DecidableEq V] (E : Finset (Finset V)) (X : Finset V) (v : V) : ℝ :=
  (((spannedEdges E X).filter (fun e => v ∈ e)).card : ℝ)

def hfun {V : Type} [DecidableEq V] (E : Finset (Finset V)) (X : Finset V) : Finset V → ℝ :=
  - indSet X + ∑ e ∈ spannedEdges E X, indSet e - ∑ v ∈ X, (degSpanned E X v - 1) • indSet {v}

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
    (∀ e ∈ E, e.card = 2) →
    ∀ A₁ A₂ : Finset V,
      hfun E (A₁ ∪ A₂) = hfun E A₁ + hfun E A₂ - hfun E (A₁ ∩ A₂) - tSet A₁ A₂

end Audit.A3076s9
