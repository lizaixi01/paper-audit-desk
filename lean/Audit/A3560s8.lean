import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s8

def laplacian_at (V : Type*) [Fintype V] (G : V → V → ℕ)
    (f : V → ℤ) (v : V) : ℤ :=
  ∑ w : V, (G v w : ℤ) * (f v - f w)

def outdeg_at (V : Type*) [Fintype V] [DecidableEq V] (G : V → V → ℕ)
    (A : Finset V) (v : V) : ℕ :=
  ∑ w ∈ Finset.univ \ A, G v w

def is_q_reduced (V : Type*) [Fintype V] [DecidableEq V] (G : V → V → ℕ)
    (q : V) (D : V → ℤ) : Prop :=
  (∀ v, v ≠ q → D v ≥ 0) ∧
  (∀ A : Finset V, A.Nonempty → (∀ v ∈ A, v ≠ q) →
    ∃ v ∈ A, D v < (outdeg_at V G A v : ℤ))

def graph_connected (V : Type*) [Fintype V] (G : V → V → ℕ) : Prop :=
  ∀ u v : V, ∃ (n : ℕ) (p : ℕ → V),
    p 0 = u ∧ p n = v ∧
    (∀ i : ℕ, i < n → G (p i) (p (i + 1)) > 0)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (G : V → V → ℕ)
    (hSymm : ∀ u v, G u v = G v u)
    (hNoLoop : ∀ v, G v v = 0)
    (hConnected : graph_connected V G)
    (q : V)
    (D E : V → ℤ)
    (hD : is_q_reduced V G q D)
    (f : V → ℤ)
    (hDE : ∀ v, D v = E v + laplacian_at V G f v),
    ((∀ v, v ≠ q → E v ≥ 0) → ∀ v, f v ≤ f q) ∧
    (∀ g : V → ℤ, (∀ v, v ≠ q → E v + laplacian_at V G g v ≥ 0) →
      ∀ v, f v - f q ≤ g v - g q)

end Audit.A3560s8
