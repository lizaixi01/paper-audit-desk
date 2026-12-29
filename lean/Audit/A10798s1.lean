import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10798s1

def has_bipartite_swapping_property {α β : Type} (g : α → α → Prop)
    (h : β → β → Prop) (f : α × Bool → β) : Prop :=
  ∃ c : α → Bool,
    ∀ ⦃x y : α⦄, g x y →
      (¬ h (f (x, false)) (f (y, true)) ∨
       ¬ h (f (x, true)) (f (y, false))) →
      c x ≠ c y

def is_bipartite_swapping_target {β : Type} (h : β → β → Prop) : Prop :=
  ∀ {α : Type} (g : α → α → Prop) (f : α × Bool → β),
    (∀ ⦃x y : α⦄, g x y → h (f (x, false)) (f (y, false))) →
    (∀ ⦃x y : α⦄, g x y → h (f (x, true)) (f (y, true))) →
    has_bipartite_swapping_property g h f

def claim_1 : Prop :=
  ∀ q : ℕ, 3 ≤ q →
    ¬ is_bipartite_swapping_target (fun x y : Fin q => x ≠ y)

end Audit.A10798s1
