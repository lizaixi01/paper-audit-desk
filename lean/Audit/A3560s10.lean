import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s10

def outdeg {V : Type} [Fintype V] [DecidableEq V] (m : V → V → ℕ) (A : Finset V) (v : V) : ℕ :=
  ∑ w ∈ Finset.univ \ A, m v w

def lap {V : Type} [Fintype V] (m : V → V → ℕ) (f : V → ℤ) : V → ℤ :=
  fun v => ∑ w, (m v w : ℤ) * (f v - f w)

def LinEquiv {V : Type} [Fintype V] (m : V → V → ℕ) (D₁ D₂ : V → ℤ) : Prop :=
  ∃ f : V → ℤ, ∀ v, D₁ v - D₂ v = lap m f v

def QReduced {V : Type} [Fintype V] [DecidableEq V] (m : V → V → ℕ) (q : V) (D : V → ℤ) : Prop :=
  (∀ v, v ≠ q → 0 ≤ D v) ∧
  ∀ A : Finset V, A.Nonempty → (∀ v ∈ A, v ≠ q) → ∃ v ∈ A, D v < (outdeg m A v : ℤ)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : V → V → ℕ)
    (hsym : ∀ v w, m v w = m w v) (hdiag : ∀ v, m v v = 0),
    (∀ v w, Relation.ReflTransGen (fun a b => m a b ≠ 0) v w) →
    ∀ (q : V) (D : V → ℤ), ∃! D' : V → ℤ, QReduced m q D' ∧ LinEquiv m D' D

end Audit.A3560s10
