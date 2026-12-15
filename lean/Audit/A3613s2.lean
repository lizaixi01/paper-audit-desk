import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s2

def IsIndependent (V : Type) (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃v w : V⦄, v ∈ S → w ∈ S → ¬ G.Adj v w

def IsIndependentFrom (V : Type) (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ ⦃a b : V⦄, a ∈ A → b ∈ B → ¬ G.Adj a b

def IsBipartition (V : Type) (G : SimpleGraph V) (W W₁ W₂ : Set V) : Prop :=
  W₁ ∪ W₂ = W ∧ Disjoint W₁ W₂ ∧ IsIndependent V G W₁ ∧ IsIndependent V G W₂

def IsBipartiteInduced (V : Type) (G : SimpleGraph V) (W : Set V) : Prop :=
  ∃ W₁ W₂ : Set V, IsBipartition V G W W₁ W₂

def independents (V : Type) (G : SimpleGraph V) : Set (Set V) :=
  {S | IsIndependent V G S}

def KSet (V : Type) (G : SimpleGraph V) : Set (Set V × Set V) :=
  {p | IsBipartiteInduced V G (p.1 ∪ p.2)}

def JSet (V : Type) (G : SimpleGraph V) : Set (Set V × Set V) :=
  {p | IsIndependentFrom V G p.1 p.2 ∧ IsBipartiteInduced V G (p.1 ∪ p.2)}

def involution (V : Type) (G : SimpleGraph V)
    (choice : ∀ W : Set V, Set V × Set V)
    (p : Set V × Set V) : Set V × Set V :=
  let W₁ := (choice (p.1 ∪ p.2)).1
  let W₂ := (choice (p.1 ∪ p.2)).2
  ((p.1 ∩ W₁) ∪ (p.2 ∩ W₂), (p.1 ∩ W₂) ∪ (p.2 ∩ W₁))

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
    (choice : ∀ W : Set V, Set V × Set V),
    (∀ W : Set V, IsBipartiteInduced V G W →
      IsBipartition V G W (choice W).1 (choice W).2) →
    (∀ p : Set V × Set V,
      p.1 ∈ independents V G → p.2 ∈ independents V G → p ∈ KSet V G) ∧
    (∀ p : Set V × Set V, p ∈ JSet V G → p ∈ KSet V G) ∧
    (∀ p : Set V × Set V,
      p ∈ KSet V G → involution V G choice p ∈ KSet V G) ∧
    (∀ p : Set V × Set V,
      p ∈ KSet V G →
        involution V G choice (involution V G choice p) = p) ∧
    (∀ p : Set V × Set V,
      p ∈ KSet V G →
        Set.ncard (involution V G choice p).1 +
            Set.ncard (involution V G choice p).2 =
          Set.ncard p.1 + Set.ncard p.2) ∧
    (∀ p : Set V × Set V,
      p.1 ∈ independents V G → p.2 ∈ independents V G →
        involution V G choice p ∈ JSet V G) ∧
    (∀ p : Set V × Set V,
      p ∈ JSet V G →
        (involution V G choice p).1 ∈ independents V G ∧
          (involution V G choice p).2 ∈ independents V G)

end Audit.A3613s2
