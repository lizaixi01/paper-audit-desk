import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s57

open scoped BigOperators

abbrev SignedGraph (V : Type) : Type :=
  (V → V → Prop) × (V → V → ℤ)

def IsSignedGraph {V : Type} (Γ : SignedGraph V) : Prop :=
  (∀ v : V, ¬(Γ.1 v v)) ∧
  (∀ u v : V, Γ.1 u v → Γ.1 v u) ∧
  (∀ u v : V, Γ.1 u v → Γ.2 u v = 1 ∨ Γ.2 u v = -1) ∧
  (∀ u v : V, Γ.1 u v → Γ.2 u v = Γ.2 v u) ∧
  (∀ v : V, Γ.2 v v = 1)

def CycleSign {V : Type} (Γ : SignedGraph V) (k : ℕ) (c : ℕ → V) : ℤ :=
  ∏ i ∈ Finset.range k, Γ.2 (c i) (c ((i + 1) % k))

def IsCycle {V : Type} (Γ : SignedGraph V) (k : ℕ) (c : ℕ → V) : Prop :=
  3 ≤ k ∧
  (∀ i j : ℕ, i < k → j < k → c i = c j → i = j) ∧
  (∀ i : ℕ, i < k → Γ.1 (c i) (c ((i + 1) % k)))

def SameComponent {V : Type} (Γ : SignedGraph V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b : V => Γ.1 a b) u v

def ComponentBalanced {V : Type} (Γ : SignedGraph V) (x : V) : Prop :=
  ∀ (k : ℕ) (c : ℕ → V),
    IsCycle Γ k c → SameComponent Γ x (c 0) → CycleSign Γ k c = 1

def CartesianAdj {ν : ℕ} {V : Fin ν → Type}
    (Γs : (i : Fin ν) → SignedGraph (V i))
    (x y : (i : Fin ν) → V i) : Prop :=
  ∃ i : Fin ν, (Γs i).1 (x i) (y i) ∧
    ∀ j : Fin ν, j ≠ i → x j = y j

def CartesianSign {ν : ℕ} {V : Fin ν → Type}
    (Γs : (i : Fin ν) → SignedGraph (V i))
    (x y : (i : Fin ν) → V i) : ℤ :=
  ∏ i : Fin ν, (Γs i).2 (x i) (y i)

def CartesianProduct {ν : ℕ} {V : Fin ν → Type}
    (Γs : (i : Fin ν) → SignedGraph (V i)) :
    SignedGraph ((i : Fin ν) → V i) :=
  (CartesianAdj Γs, CartesianSign Γs)

def claim_1 : Prop :=
  ∀ (ν : ℕ), 0 < ν →
  ∀ (V : Fin ν → Type) (Γs : (i : Fin ν) → SignedGraph (V i)),
    (∀ i : Fin ν, IsSignedGraph (Γs i)) →
    ∀ x : (i : Fin ν) → V i,
      (∀ y : (i : Fin ν) → V i,
        SameComponent (CartesianProduct Γs) x y ↔
          (∀ i : Fin ν, SameComponent (Γs i) (x i) (y i))) ∧
      (ComponentBalanced (CartesianProduct Γs) x ↔
        (∀ i : Fin ν, ComponentBalanced (Γs i) (x i)))

end Audit.A3636s57
