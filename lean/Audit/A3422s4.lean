import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s4

structure RelStr where
  carrier : Type
  rel : ∀ k : Nat, (Fin k → carrier) → Prop

structure FinitaryOp (D : Type) where
  arity : Nat
  apply : (Fin arity → D) → D

def PreservesAll (Θ : RelStr) (f : FinitaryOp Θ.carrier) : Prop :=
  ∀ k : Nat, ∀ t : Fin f.arity → (Fin k → Θ.carrier),
    (∀ i : Fin f.arity, Θ.rel k (t i)) →
    Θ.rel k (fun j => f.apply (fun i => t i j))

def EndSet (Θ : RelStr) : Set (FinitaryOp Θ.carrier) :=
  { f | f.arity = 1 ∧ PreservesAll Θ f }

def IsAutomorphism (Θ : RelStr) (α : Θ.carrier ≃ Θ.carrier) : Prop :=
  ∀ k : Nat, ∀ t : Fin k → Θ.carrier,
    Θ.rel k t ↔ Θ.rel k (fun j => α (t j))

def Orbit2 (Θ : RelStr) : Type :=
  { S : Set (Θ.carrier × Θ.carrier) //
    ∃ a : Θ.carrier × Θ.carrier, ∀ b : Θ.carrier × Θ.carrier,
      b ∈ S ↔ ∃ α : Θ.carrier ≃ Θ.carrier,
        IsAutomorphism Θ α ∧ α a.1 = b.1 ∧ α a.2 = b.2 }

def IsClosedClone (D : Type) (S : Set (FinitaryOp D)) : Prop :=
  (∀ (n : Nat) (i : Fin n),
    (⟨n, fun x => x i⟩ : FinitaryOp D) ∈ S) ∧
  (∀ (g : FinitaryOp D) (n : Nat) (fs : Fin g.arity → FinitaryOp D)
    (h : ∀ i, (fs i).arity = n),
    g ∈ S → (∀ i, fs i ∈ S) →
    (⟨n, fun x : Fin n → D =>
      g.apply (fun i => (fs i).apply (fun j => x (Fin.cast (h i) j)))⟩ :
      FinitaryOp D) ∈ S) ∧
  (∀ f : FinitaryOp D,
    (∀ F : Finset (Fin f.arity → D), ∃ g ∈ S, ∃ h : g.arity = f.arity,
      ∀ x ∈ F, g.apply (fun j => x (Fin.cast h j)) = f.apply x) →
    f ∈ S)

def GeneratedClone (D : Type) (A : Set (FinitaryOp D)) :
    Set (FinitaryOp D) :=
  { f | ∀ S : Set (FinitaryOp D), IsClosedClone D S → A ⊆ S → f ∈ S }

def MinimalAboveEnd (Θ : RelStr) (S : Set (FinitaryOp Θ.carrier)) : Prop :=
  EndSet Θ ⊂ S ∧
  ∀ E : Set (FinitaryOp Θ.carrier), IsClosedClone Θ.carrier E →
    EndSet Θ ⊂ E → E ⊆ S → E = S

def claim_1 : Prop :=
  ∀ Θ : RelStr, Finite (Orbit2 Θ) →
  ∀ S : Set (FinitaryOp Θ.carrier), IsClosedClone Θ.carrier S →
    MinimalAboveEnd Θ S →
    ∃ f : FinitaryOp Θ.carrier,
      f.arity ≤ 2 * Nat.card (Orbit2 Θ) - 1 ∧
      GeneratedClone Θ.carrier (EndSet Θ ∪ {f}) = S

end Audit.A3422s4
