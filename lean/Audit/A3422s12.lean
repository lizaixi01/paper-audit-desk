import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s12

structure RelationalStructure (D : Type) where
  signature : Type
  arity : signature → Nat
  rel : ∀ s : signature, Set (Fin (arity s) → D)

inductive Formula {D : Type} (Δ : RelationalStructure D) : Type where
  | rel (s : Δ.signature) (args : Fin (Δ.arity s) → Nat)
  | eq (a b : Nat)
  | neg (φ : Formula Δ)
  | conj (φ ψ : Formula Δ)
  | exists (v : Nat) (φ : Formula Δ)

def Satisfies {D : Type} (Δ : RelationalStructure D) :
    Formula Δ → (Nat → D) → Prop
  | .rel s args, env => (fun i => env (args i)) ∈ Δ.rel s
  | .eq a b, env => env a = env b
  | .neg φ, env => ¬ Satisfies Δ φ env
  | .conj φ ψ, env => Satisfies Δ φ env ∧ Satisfies Δ ψ env
  | .exists v φ, env => ∃ x : D, Satisfies Δ φ (Function.update env v x)

def FirstOrderDefines {D : Type} (Δ : RelationalStructure D) (n : Nat)
    (S : Set (Fin n → D)) : Prop :=
  ∃ φ : Formula Δ,
    ∀ x : Fin n → D,
      x ∈ S ↔ ∃ env : Nat → D,
        (∀ i : Fin n, env i.val = x i) ∧ Satisfies Δ φ env

def Reduct {D : Type} (Γ Δ : RelationalStructure D) : Prop :=
  ∀ s : Γ.signature,
    FirstOrderDefines Δ (Γ.arity s) (Γ.rel s)

def Preserves {D : Type} (Θ : RelationalStructure D) (f : D ≃ D) : Prop :=
  ∀ s : Θ.signature, ∀ x : Fin (Θ.arity s) → D,
    x ∈ Θ.rel s → (fun i => f (x i)) ∈ Θ.rel s

def Aut {D : Type} (Θ : RelationalStructure D) : Set (D ≃ D) :=
  {f : D ≃ D | Preserves Θ f ∧ Preserves Θ f.symm}

def claim_1 : Prop :=
  ∀ (D : Type) (Θ Δ : RelationalStructure D),
    Reduct Θ Δ → Aut Θ ⊇ Aut Δ

end Audit.A3422s12
