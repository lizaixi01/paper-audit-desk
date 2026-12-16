import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s22

universe u

def FinitaryOp (α : Type u) := Σ' n : ℕ, (Fin n → α) → α

def arityOf {α : Type u} (f : FinitaryOp α) : ℕ := f.fst

def bodyOf {α : Type u} (f : FinitaryOp α) (n : ℕ) (h : f.fst = n) : (Fin n → α) → α :=
  cast (congrArg (fun k => (Fin k → α) → α) h) f.snd

def composeOp (α : Type u) (m n : ℕ) (g : (Fin m → α) → α) (f : Fin m → (Fin n → α) → α) : (Fin n → α) → α :=
  fun x => g (fun i => f i x)

def IsClone (α : Type u) (S : Set (FinitaryOp α)) : Prop :=
  (∀ n : ℕ, ∀ i : Fin n, (⟨n, fun x => x i⟩ : FinitaryOp α) ∈ S) ∧
  (∀ (m n : ℕ) (g : (Fin m → α) → α) (f : Fin m → (Fin n → α) → α),
    (⟨m, g⟩ : FinitaryOp α) ∈ S → (∀ i : Fin m, (⟨n, f i⟩ : FinitaryOp α) ∈ S) →
    (⟨n, composeOp α m n g f⟩ : FinitaryOp α) ∈ S)

def IsClosedClone (α : Type u) (S : Set (FinitaryOp α)) : Prop :=
  IsClone α S ∧
  ∀ (n : ℕ) (f : (Fin n → α) → α),
    (∀ F : Set (Fin n → α), F.Finite → ∃ g ∈ S, ∃ (h : g.fst = n), ∀ x ∈ F, bodyOf g n h x = f x) →
    (⟨n, f⟩ : FinitaryOp α) ∈ S

def genClosedClone (α : Type u) (X : Set (FinitaryOp α)) : Set (FinitaryOp α) :=
  ⋂ S ∈ {S : Set (FinitaryOp α) | IsClosedClone α S ∧ X ⊆ S}, S

def IsMinimalAbove (α : Type u) (C D : Set (FinitaryOp α)) : Prop :=
  IsClosedClone α C ∧ IsClosedClone α D ∧ C ⊂ D ∧
  ∀ E, IsClosedClone α E → C ⊂ E → E ⊆ D → E = D

def claim_1 : Prop :=
  ∀ (α : Type u) (C D : Set (FinitaryOp α)),
    IsMinimalAbove α C D →
    ∃ f : FinitaryOp α, f ∉ C ∧ D = genClosedClone α (C ∪ {f})

end Audit.A3422s22
