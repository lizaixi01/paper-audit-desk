import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2807s3

noncomputable def wordDeg {θ : ℕ} (w : List (Fin θ)) : Fin θ →₀ ℕ :=
  (w.map fun i => Finsupp.single i 1).sum

noncomputable def mono {k : Type*} [Field k] {θ : ℕ} (w : List (Fin θ)) : TensorAlgebra k (Fin θ → k) :=
  w.foldl (fun acc i => acc * TensorAlgebra.ι k (Pi.single i 1)) 1

def homog {k : Type*} [Field k] {θ : ℕ} (x : TensorAlgebra k (Fin θ → k)) (α : Fin θ →₀ ℕ) : Prop :=
  x ∈ Submodule.span k {y : TensorAlgebra k (Fin θ → k) | ∃ w : List (Fin θ), wordDeg w = α ∧ mono w = y}

def degLt {θ : ℕ} (β α : Fin θ →₀ ℕ) : Prop :=
  ∀ i : Fin θ, β i < α i

noncomputable def lowerIdeal {k : Type*} [Field k] {θ : ℕ} (G : Set (TensorAlgebra k (Fin θ → k))) (α : Fin θ →₀ ℕ) : Ideal (TensorAlgebra k (Fin θ → k)) :=
  Ideal.span {x ∈ G | ∃ β : Fin θ →₀ ℕ, homog x β ∧ degLt β α}

def claim_1 : Prop :=
  ∀ (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (θ : ℕ)
    (I : Ideal (TensorAlgebra k (Fin θ → k)))
    (S T : Set (TensorAlgebra k (Fin θ → k))),
    (∀ x ∈ I, x ∈ Ideal.span {y ∈ I | ∃ α : Fin θ →₀ ℕ, homog y α}) ∧
    Ideal.span S = I ∧
    (∀ s ∈ S, ∃ α : Fin θ →₀ ℕ, homog s α) ∧
    (∀ S' : Set (TensorAlgebra k (Fin θ → k)), S' ⊂ S → Ideal.span S' ≠ I) ∧
    Ideal.span T = I ∧
    (∀ t ∈ T, ∃ α : Fin θ →₀ ℕ, homog t α) ∧
    (∀ T' : Set (TensorAlgebra k (Fin θ → k)), T' ⊂ T → Ideal.span T' ≠ I) ∧
    (∀ α : Fin θ →₀ ℕ, (∀ i : Fin θ, 0 < α i) → Set.encard {s ∈ S | homog s α} ≤ 1) ∧
    (∀ α : Fin θ →₀ ℕ, (∀ i : Fin θ, 0 < α i) → Set.encard {t ∈ T | homog t α} ≤ 1) →
    ∀ s ∈ S, ∀ α : Fin θ →₀ ℕ, homog s α →
      ∃ t ∈ T, ∃ c : kˣ, homog t α ∧
        s - (c : k) • t ∈ lowerIdeal S α ∧
        lowerIdeal S α = lowerIdeal T α

end Audit.A2807s3
