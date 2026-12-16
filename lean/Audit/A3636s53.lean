import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s53

universe u

def IsSigning {V : Type u} (Adj : V → V → Prop) (σ : V → V → ℤ) : Prop :=
  (∀ x y : V, Adj x y → σ x y = 1 ∨ σ x y = -1) ∧
  (∀ x y : V, ¬ Adj x y → σ x y = 0)

def NEPSAdj {ν : ℕ} {V : Fin ν → Type u}
    (Adj : ∀ i : Fin ν, V i → V i → Prop)
    (β : Fin ν → ℤ)
    (u v : ∀ i : Fin ν, V i) : Prop :=
  (∀ i : Fin ν, β i = 0 → u i = v i) ∧
  (∀ i : Fin ν, β i = 1 → Adj i (u i) (v i))

open Classical in
noncomputable def diffVec {ν : ℕ} {V : Fin ν → Type u}
    (u v : ∀ i : Fin ν, V i) : Fin ν → ℤ :=
  fun j => if u j = v j then 0 else 1

def claim_1 : Prop :=
  ∀ (ν : ℕ) (V : Fin ν → Type u)
    (Adj : ∀ i : Fin ν, V i → V i → Prop)
    (hsymm : ∀ i : Fin ν, ∀ x y : V i, Adj i x y → Adj i y x)
    (hloop : ∀ i : Fin ν, ∀ x : V i, ¬ Adj i x x)
    (σ : ∀ i : Fin ν, V i → V i → ℤ)
    (hσ : ∀ i : Fin ν, IsSigning (Adj i) (σ i))
    (β : Fin ν → ℤ) (hβ : ∀ i : Fin ν, β i = 0 ∨ β i = 1),
    ∀ u v : ∀ i : Fin ν, V i,
      NEPSAdj Adj β u v ↔ diffVec u v = β

end Audit.A3636s53
