import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s1

def independentFrom {V : Type} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

def isIndependent {V : Type} (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b

def isBipartiteOn {V : Type} (G : SimpleGraph V) (A : Set V) : Prop :=
  ∃ c : V → Bool, ∀ a ∈ A, ∀ b ∈ A, G.Adj a b → c a ≠ c b

def independentSets {V : Type} (G : SimpleGraph V) :=
  { A : Finset V // isIndependent G A }

def separatedPairs {V : Type} (G : SimpleGraph V) :=
  { p : Finset V × Finset V //
    independentFrom G p.1 p.2 ∧
      isBipartiteOn G ((p.1 : Set V) ∪ (p.2 : Set V)) }

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∃ e : (independentSets G × independentSets G) ≃ separatedPairs G,
      ∀ p : independentSets G × independentSets G,
        p.1.val.card + p.2.val.card =
          (e p).val.1.card + (e p).val.2.card

end Audit.A3613s1
