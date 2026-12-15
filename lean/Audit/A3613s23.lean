import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s23

def K3Adj : Fin 3 → Fin 3 → Prop := fun a b => a ≠ b

def doubleCoverAdj : (Fin 3 × Fin 2) → (Fin 3 × Fin 2) → Prop :=
  fun x y => x.2 ≠ y.2 ∧ x.1 ≠ y.1

def copiesAdj (t : ℕ) {V : Type*} (r : V → V → Prop) :
    (Fin t × V) → (Fin t × V) → Prop :=
  fun x y => x.1 = y.1 ∧ r x.2 y.2

def homSet {V W : Type*} (r : V → V → Prop) (s : W → W → Prop) : Set (V → W) :=
  {f | ∀ u v, r u v → s (f u) (f v)}

def homWeight {V W : Type*} [Fintype V] (Λ : W → ℝ) (f : V → W) : ℝ :=
  ∏ v : V, Λ (f v)

def claim_1 : Prop :=
  ∀ ℓ : ℕ, 5 ≤ ℓ → ∀ Λ : Fin 3 → ℝ, (∀ i, 0 < Λ i) →
    ∃ φ : homSet (copiesAdj (2 * ℓ) K3Adj) K3Adj →
      homSet (copiesAdj ℓ doubleCoverAdj) K3Adj,
      Function.Injective φ ∧ ∀ f, homWeight Λ (φ f).1 = homWeight Λ f.1

end Audit.A3613s23
