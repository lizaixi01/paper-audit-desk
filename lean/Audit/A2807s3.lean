import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2807s3

noncomputable def tensorWordFun (k : Type) [Field k] (θ : ℕ)
    (V : Type) [AddCommGroup V] [Module k V] (x : Fin θ → V)
    (l : List (Fin θ)) : TensorAlgebra k V :=
  (l.map (fun i => TensorAlgebra.ι k (x i))).prod

noncomputable def tensorWordCount (θ : ℕ) (l : List (Fin θ)) : Fin θ → ℕ :=
  fun i => l.count i

noncomputable def tensorHomogPart (k : Type) [Field k] (θ : ℕ)
    (V : Type) [AddCommGroup V] [Module k V] (x : Fin θ → V)
    (α : Fin θ → ℕ) : Submodule k (TensorAlgebra k V) :=
  Submodule.span k (Set.range fun l : {w : List (Fin θ) // tensorWordCount θ w = α} =>
    tensorWordFun k θ V x l.1)

def tensorIsHomog (k : Type) [Field k] (θ : ℕ)
    (V : Type) [AddCommGroup V] [Module k V] (x : Fin θ → V)
    (α : Fin θ → ℕ) (z : TensorAlgebra k V) : Prop :=
  z ∈ tensorHomogPart k θ V x α

def idealDegreeLt (θ : ℕ) (β α : Fin θ → ℕ) : Prop := ∀ i, β i < α i

noncomputable def idealLowerPart (k : Type) [Field k] (θ : ℕ)
    (V : Type) [AddCommGroup V] [Module k V] (x : Fin θ → V)
    (S : Set (TensorAlgebra k V)) (α : Fin θ → ℕ) : Ideal (TensorAlgebra k V) :=
  Ideal.span {z | z ∈ S ∧ ∃ β, idealDegreeLt θ β α ∧ tensorIsHomog k θ V x β z}

def claim_1 : Prop :=
  ∀ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharZero k)
    (θ : ℕ) (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
    (_ : Module.finrank k V = θ) (x : Fin θ → V) (_ : LinearIndependent k x)
    (_ : Submodule.span k (Set.range x) = ⊤)
    (I : Ideal (TensorAlgebra k V))
    (_ : Ideal.span {z | z ∈ I ∧ ∃ α : Fin θ → ℕ, tensorIsHomog k θ V x α z} = I)
    (S T : Set (TensorAlgebra k V)),
    Ideal.span S = I →
    Ideal.span T = I →
    (∀ s ∈ S, ∃ α : Fin θ → ℕ, tensorIsHomog k θ V x α s) →
    (∀ t ∈ T, ∃ α : Fin θ → ℕ, tensorIsHomog k θ V x α t) →
    (∀ S' ⊆ S, Ideal.span S' = I → S' = S) →
    (∀ T' ⊆ T, Ideal.span T' = I → T' = T) →
    (∀ α : Fin θ → ℕ, ∀ s₁ ∈ S, ∀ s₂ ∈ S,
      tensorIsHomog k θ V x α s₁ → tensorIsHomog k θ V x α s₂ → s₁ = s₂) →
    (∀ α : Fin θ → ℕ, ∀ t₁ ∈ T, ∀ t₂ ∈ T,
      tensorIsHomog k θ V x α t₁ → tensorIsHomog k θ V x α t₂ → t₁ = t₂) →
    ∀ s ∈ S, ∀ α : Fin θ → ℕ, tensorIsHomog k θ V x α s →
      ∃ t ∈ T, tensorIsHomog k θ V x α t ∧
        ∃ c : k, c ≠ 0 ∧
          s - c • t ∈ idealLowerPart k θ V x S α ∧
          idealLowerPart k θ V x S α = idealLowerPart k θ V x T α

end Audit.A2807s3
